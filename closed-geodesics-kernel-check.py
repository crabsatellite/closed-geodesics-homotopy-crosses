"""Replay Homotopy CROSSes closed-geodesic endpoints from source and run `leanchecker --fresh`."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


PROJECT = Path(__file__).resolve().parent
TOOLCHAIN_DIR = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1"
LEAN_EXE_SHA256 = "fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b"
LEANCHECKER_EXE_SHA256 = "1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f"
MATHLIB_REVISION = "d13f23b723b8a846827a245b89c10fc7d3f11612"

KERNEL_ONLY_MODULES = (
    "HomotopyCrossCarriers",
    "HomotopyCrossCriticalBands",
    "HomotopyCrossDegreeCompensation",
    "HomotopyCrossFreeLoopAndEquivariant",
    "HomotopyCrossGateStatements",
)
KERNEL_ONLY_CHECK_ROOTS = (
    "HomotopyCrossCarriers",
    "HomotopyCrossCriticalBands",
    "HomotopyCrossDegreeCompensation",
    "HomotopyCrossFreeLoopAndEquivariant",
    "HomotopyCrossGateStatements",
)

REFGATED_MODULES = KERNEL_ONLY_MODULES + ("HomotopyCrossReferenceGate",)
REFGATED_CHECK_ROOTS = ("HomotopyCrossReferenceGate",)
REFGATED_ENDPOINTS = (
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopySphere_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_standardSphere_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyComplexProj_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyQuaternionicProj_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCayleyPlane_refGated",
    "HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_mod2HomologySphere_refGated",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REFGATED_GATE_AXIOMS = {
    "HomotopyCrossReferenceGate.rg_clivio_cor45_gh_naturality",
    "HomotopyCrossReferenceGate.rg_cdz_model_cohomology_and_borel",
    "HomotopyCrossReferenceGate.rg_cdz_prop28_target_cut",
    "HomotopyCrossReferenceGate.rg_bmw_thm41_fixed_degree_filling",
    "HomotopyCrossReferenceGate.rg_cdz_thm33_good_cover_bridge",
    "HomotopyCrossReferenceGate.rg_cdz_thm61_finite_prime_criterion",
}
REFGATED_ALLOWED_AXIOMS = STANDARD_AXIOMS | REFGATED_GATE_AXIOMS
GATE_IDS = (
    "RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY",
    "RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL",
    "RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS",
    "RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING",
    "RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE",
    "RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION",
)


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def require_sha256(path: Path, expected: str) -> None:
    if sha256_file(path) != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def git_head(repository: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()


def verify_environment(build_dir: Path) -> tuple[Path, Path, dict[str, str]]:
    lean_bin = TOOLCHAIN_DIR / "bin"
    lean = lean_bin / "lean.exe"
    checker = lean_bin / "leanchecker.exe"
    require_sha256(lean, LEAN_EXE_SHA256)
    require_sha256(checker, LEANCHECKER_EXE_SHA256)

    manifest_path = PROJECT / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages_dir = PROJECT / manifest.get("packagesDir", ".lake/packages")
    cache_rel = Path(".lake", "build", "lib", "lean")

    mathlib_seen = False
    search_paths = [build_dir]
    for package in manifest["packages"]:
        name = package["name"]
        rev = package["rev"]
        directory = packages_dir / name
        if git_head(directory) != rev:
            raise RuntimeError(f"dependency checkout revision changed for {name}")
        if name == "mathlib":
            if rev != MATHLIB_REVISION:
                raise RuntimeError(f"mathlib revision {rev} != expected {MATHLIB_REVISION}")
            mathlib_seen = True
        if (directory / cache_rel).is_dir():
            search_paths.append(directory / cache_rel)
    if not mathlib_seen:
        raise RuntimeError("mathlib entry missing from lake-manifest.json")

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_paths))
    env["LEAN_SYSROOT"] = str(TOOLCHAIN_DIR)
    env["PATH"] = f"{lean_bin}{os.pathsep}{env.get('PATH', '')}"
    return lean, checker, env


def check_lease(policy_filename: str) -> dict:
    policy = json.loads((PROJECT / policy_filename).read_text(encoding="utf-8"))
    receipt_path = PROJECT / policy["receipt_path"]
    lease_path = receipt_path.with_suffix(receipt_path.suffix + ".lock")
    lease = json.loads(lease_path.read_text(encoding="utf-8"))
    if lease["pid"] != os.getppid() or lease["receipt_id"] != policy["receipt_id"]:
        raise RuntimeError("Paper Infrastructure execution lease does not match this verifier")
    return policy


def compile_and_collect_axioms(
    lean: Path, env: dict[str, str], build_dir: Path, modules: tuple[str, ...]
) -> dict[str, set[str]]:
    outputs = []
    for module in modules:
        output = build_dir / f"{module}.olean"
        result = subprocess.run(
            [str(lean), "--trust=0", f"--root={PROJECT}", "-o", str(output), f"{module}.lean"],
            cwd=PROJECT,
            env=env,
            check=True,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=240,
        )
        print(result.stdout, end="", flush=True)
        outputs.append(result.stdout)

    combined = "\n".join(outputs)
    collected: dict[str, set[str]] = {}
    for name, axioms in re.findall(
        r"'([^']+)' depends on axioms: \[([^\]]+)\]", combined
    ):
        collected[name] = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", combined):
        collected[name] = set()
    return collected


def verify_reference_gate_metadata() -> None:
    gates_doc = json.loads(
        (PROJECT / "closed-geodesics-reference-gates.json").read_text(encoding="utf-8")
    )
    ev_doc = json.loads(
        (PROJECT / "closed-geodesics-reference-gate-evidence.json").read_text(encoding="utf-8")
    )

    gate_map = {g["id"]: g for g in gates_doc["gates"]}
    ev_map = {r["gate_id"]: r for r in ev_doc["receipts"]}
    if set(gate_map.keys()) != set(GATE_IDS) or set(ev_map.keys()) != set(GATE_IDS):
        raise RuntimeError("reference gate ID set mismatch")

    for gate_id in GATE_IDS:
        gate = gate_map[gate_id]
        receipt = ev_map[gate_id]
        if gate.get("status") != "active":
            raise RuntimeError(f"active reference gate {gate_id} missing")
        if receipt.get("review", {}).get("status") != "verified":
            raise RuntimeError(f"verified evidence receipt for {gate_id} missing")
        stmt_path = PROJECT / gate["statement_file"]
        actual_sha = sha256_file(stmt_path)
        if actual_sha != gate["statement_sha256"]:
            raise RuntimeError(f"statement_sha256 mismatch for {gate_id} in gates JSON")
        if actual_sha != receipt["formalization"]["statement_sha256"]:
            raise RuntimeError(f"statement_sha256 mismatch for {gate_id} in evidence JSON")
        if gate.get("lean_declaration") not in REFGATED_GATE_AXIOMS:
            raise RuntimeError(f"unexpected lean_declaration for {gate_id}: {gate.get('lean_declaration')}")
        print(f"reference_gate_verified={gate_id}", flush=True)


def run_fresh_checker(checker: Path, env: dict[str, str], roots: tuple[str, ...]) -> None:
    for root in roots:
        subprocess.run(
            [str(checker), "--fresh", "-v", root],
            cwd=PROJECT,
            env=env,
            check=True,
            timeout=600,
        )


def verify_kernel_only() -> None:
    policy = check_lease("closed-geodesics-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    with tempfile.TemporaryDirectory(prefix="closed_geodesics_kernel_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, KERNEL_ONLY_MODULES)
        for endpoint in contract["endpoint_declarations"]:
            if endpoint not in audited or not audited[endpoint].issubset(allowed_axioms):
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, KERNEL_ONLY_CHECK_ROOTS)
        print("closed_geodesics_fresh_kernel_replay=passed", flush=True)


def verify_reference_gated() -> None:
    check_lease("closed-geodesics-refgated-policy.json")
    verify_reference_gate_metadata()

    with tempfile.TemporaryDirectory(prefix="closed_geodesics_refgated_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, REFGATED_MODULES)
        for endpoint in REFGATED_ENDPOINTS:
            if endpoint not in audited or audited[endpoint] != REFGATED_ALLOWED_AXIOMS:
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, REFGATED_CHECK_ROOTS)
        print("closed_geodesics_refgated_fresh_replay=passed", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("kernel-only", "reference-gated"),
        default="kernel-only",
        help="Verification slice to compile and replay.",
    )
    args = parser.parse_args()
    if args.mode == "kernel-only":
        verify_kernel_only()
    else:
        verify_reference_gated()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
