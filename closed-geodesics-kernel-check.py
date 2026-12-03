"""Replay audited closed-geodesic components from source and run `leanchecker --fresh`."""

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
)

KERNEL_ONLY_CHECK_ROOTS = (
    "HomotopyCrossDegreeCompensation",
    "HomotopyCrossFreeLoopAndEquivariant",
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
    lean: Path, env: dict[str, str], build_dir: Path, endpoints: list[str]
) -> dict[str, set[str]]:
    for module in KERNEL_ONLY_MODULES:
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

    audit_path = build_dir / "ClosedGeodesicsAxiomAudit.lean"
    audit_lines = [f"import {module}" for module in KERNEL_ONLY_MODULES]
    audit_lines.extend(f"#print axioms {endpoint}" for endpoint in endpoints)
    audit_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
    audit = subprocess.run(
        [str(lean), "--trust=0", f"--root={build_dir}", str(audit_path)],
        cwd=PROJECT,
        env=env,
        check=True,
        text=True,
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=240,
    )
    print(audit.stdout, end="", flush=True)
    collected: dict[str, set[str]] = {}
    for name, axioms in re.findall(
        r"'([^']+)' depends on axioms: \[([^\]]+)\]", audit.stdout
    ):
        collected[name] = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", audit.stdout):
        collected[name] = set()
    return collected


def run_fresh_checker(checker: Path, env: dict[str, str], roots: tuple[str, ...]) -> None:
    for root in roots:
        subprocess.run(
            [str(checker), "--fresh", root],
            cwd=PROJECT,
            env=env,
            check=True,
            timeout=2400,
        )


def verify_kernel_only() -> None:
    policy = check_lease("closed-geodesics-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    with tempfile.TemporaryDirectory(prefix="closed_geodesics_kernel_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        endpoints = contract["endpoint_declarations"]
        audited = compile_and_collect_axioms(lean, env, build_dir, endpoints)
        for endpoint in endpoints:
            if endpoint not in audited or not audited[endpoint].issubset(allowed_axioms):
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, KERNEL_ONLY_CHECK_ROOTS)
        print("closed_geodesics_fresh_kernel_replay=passed", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("kernel-only", "reference-gated"),
        default="kernel-only",
        help="Kernel-only component replay. The former reference-gated mode is retired.",
    )
    args = parser.parse_args()
    if args.mode == "reference-gated":
        parser.error("reference-gated is retired and historical-only")
    verify_kernel_only()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
