# Closed Geodesics on Homotopy Rank-One Spaces

Manuscript and Lean 4 formalization answering Open Question 1 in Section 7 of Chen, Deng, and Zhang (`arXiv:2610.21054v2`), establishing the existence of infinitely many nonconstant prime closed $g$-geodesics with pairwise distinct geometric images under every smooth Riemannian metric $g$ on every closed smooth manifold $M$ homotopy equivalent to a simply connected compact rank-one symmetric space (`CROSS`) — $S^n$ ($n \ge 2$), $\mathbb{C}P^m$ ($m \ge 1$), $\mathbb{H}P^m$ ($m \ge 1$), or $\mathbb{O}P^2$ — together with an independent appendix (`Appendix A`) treating simply connected closed smooth mod-$2$ homology $n$-spheres ($n \ge 2$) via degree-$1$ pinch maps.

[Read the paper (PDF)](Closed-Geodesics-on-Homotopy-Rank-One-Spaces.pdf) · [LaTeX source](paper.tex) · [BibTeX](references.bib) · [Formalization Boundary Report](FORMALIZATION_BOUNDARY_REPORT.md)

## Paper and Theorem Summary

- **Main Theorem (`Theorem 1.1`, Answering Chen–Deng–Zhang §7 Question 1):** Crediting Chen–Deng–Zhang (`arXiv:2610.21054v2`, §7) for posing the homotopy-equivalence extension and noting unfiltered based Goresky–Hingston power transport via Clivio (`arXiv:2510.23812v1`), `Theorem 1.1` covers every closed smooth manifold $M$ homotopy equivalent to $S^n$ ($n \ge 2$, including all exotic smooth spheres in dimensions $n \ge 5$), $\mathbb{C}P^m$ ($m \ge 1$), $\mathbb{H}P^m$ ($m \ge 1$), or $\mathbb{O}P^2$ (note $\mathbb{C}P^1 \cong S^2$ and $\mathbb{H}P^1 \cong S^4$; the dedicated projective Lean corollaries specialize $m \ge 2$), as well as any smooth $4$-manifold homotopy equivalent to $S^4$ or $\mathbb{C}P^2$, under every smooth Riemannian metric $g$ without bumpy, pinching, or metric-symmetry hypotheses.
- **Target-Metric Pipeline Proved Kernel-Only:** Extending the strategy of Chen–Deng–Zhang (`arXiv:2610.21054v2`) beyond metric models, the newly formalized target-metric reductions prove: (i) mod-$2$ Goresky–Hingston cohomology naturality via integral/$\mathbb{Z}_{(2)}$ lifting; (ii) Fekete critical/threshold bands and degree-independent length compensation $c_r - t_r \le c_1$; (iii) same-diagram degree-$0$ unit recovery $[D_T^R(Y_r)] = [1]$ and uniform filling $D_\ell$ across all degrees from Block–Manin–Weinberger fixed-degree bounds at $0 \le b < \nu$ alone; (iv) filtered Mayer–Vietoris finite-cover induction and length-to-root-energy sublevel transfer; and (v) equivariant Borel pullback of the $R$- and $G$-equivariant splitting and odd-indexed class gaps.
- **Appendix A — Simply Connected Mod-2 Homology Spheres (`Theorem A.1`):** For any closed simply connected smooth $n$-manifold ($n \ge 2$) with $H_*(M; \mathbb{F}_2) \cong H_*(S^n; \mathbb{F}_2)$, an independent degree-$1$ pinch-map argument via Eilenberg–Moore mod-$2$ collapse, $\mathbb{Z}_{(2)}$-local Serre torsion-freeness, and local-coefficient Borel spectral sequences establishes infinitely many geometrically distinct prime closed $g$-geodesics for every smooth metric $g$. Appendix A explicitly documents prior positive-characteristic coverage by Saneblidze (2011, noting the Moore-space $Y = S^2 \cup_p e^3$, $p \ge 5$, counterexample to the $\mathbb{Z}$-ring biconditional) and Jones–McCleary (*Algebr. Geom. Topol.* 16 (2016), Theorem 1.2 & Proposition 3.1), and does not claim the odd-torsion subclass as a newly discovered manifold family.

## Lean 4 Formalization and Verification Scope

The Lean 4 formalization is pinned to **Lean `v4.34.1`** and **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**. It separates kernel-checked local proofs from six explicitly source-locked external reference gates:

| Layer | Module(s) | Axioms | Formalized Content |
| --- | --- | --- | --- |
| **Kernel-Only Core** | [HomotopyCrossCarriers.lean](HomotopyCrossCarriers.lean)<br>[HomotopyCrossCriticalBands.lean](HomotopyCrossCriticalBands.lean)<br>[HomotopyCrossDegreeCompensation.lean](HomotopyCrossDegreeCompensation.lean)<br>[HomotopyCrossFreeLoopAndEquivariant.lean](HomotopyCrossFreeLoopAndEquivariant.lean) | Subsets of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`) | Riemannian closed geodesics & geometric image equivalence; literal `SphereSpace`, `ComplexProjSpace`, `QuaternionicProjSpace`, `CayleyPlaneSpace`; `CrossModel` invariants; Fekete bands, $c_r - t_r \le c_1$, positive slope, two-column window; integral-to-mod-2 GH UCT naturality, $(2k+1)_2 = 1$, $2e < \nu$; target-metric unit recovery & degree-independent filling $D_\ell$; Mayer–Vietoris induction, constant-loop splitting, $\ell \to \sqrt{E}$ transfer; projective quadratic/Chebyshev algebra; equivariant Borel pullback. |
| **Pure Gate Specifications** | [HomotopyCrossGateStatements.lean](HomotopyCrossGateStatements.lean) | Zero axioms (`Prop` specs; standard axioms on 4 helper theorems) | Connectedness of `SphereSpace n`; `TargetManifoldHypothesis` (`M ≃ₕ K.ModelSpace` or `[SimplyConnectedSpace M]` + `singularHomologyFunctor (ZMod 2)`); `TargetCutInfrastructure`; `GoodCoverFreeLoopBridge`; `ClivioIntegralTransportData`; source-locked `Prop` specifications for all 6 gates (`SHA-256 = fdcad186c81a92d856f2ff9d6e75a8372789bcbadcd4548432c146046e91566b`). |
| **Reference-Gated Endpoints** | [HomotopyCrossReferenceGate.lean](HomotopyCrossReferenceGate.lean) | Standard axioms + 6 isolated `rg_*` axioms | Assembles `cdzHypotheses_of_targetManifold_refGated` solely via the Kernel-Only bridges and proves 7 headline endpoints (`homotopyCROSS`, `homotopySphere`, `standardSphere`, `homotopyComplexProj`, `homotopyQuaternionicProj`, `homotopyCayleyPlane`, `mod2HomologySphere`). |

### Source Lock & Upstream Verification Status of the 6 Reference Gates

- **`RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY` (`unverified preprint`):** Clivio, *Naturality of the Goresky–Hingston coproduct*, `arXiv:2510.23812v1` (Oct 2025), Prop. 2.12 & Cor. 4.3–4.5.
- **`RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL` (`mixed: James/Eilenberg–Moore published; CDZ v2 unverified preprint`):** James (*Ann. of Math.* 1955), Eilenberg–Moore (*Comment. Math. Helv.* 1966), Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), Lemma 2.10, Prop. 2.11, Prop. 4.1, Thm. 5.1.
- **`RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS` (`unverified preprint`):** Chen–Deng–Zhang `arXiv:2610.21054v2`, §§2.1–2.2 Prop. 2.4 & Prop. 2.8, §2.4 Lemmas 2.13–2.15 & App. A.
- **`RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING` (`peer-reviewed published`):** Block–Manin–Weinberger, *Geom. Funct. Anal.* (2026), DOI `10.1007/s00039-026-00752-2` (`arXiv:2505.16907v2` Thm. 4.1(ii); CDZ Lemma 2.17) — invoked strictly at fixed degrees $0 \le b < \nu$.
- **`RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE` (`unverified preprint`):** Chen–Deng–Zhang `arXiv:2610.21054v2`, §3 Thm. 3.3 & Cor. 3.4.
- **`RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION` (`unverified preprint`):** Chen–Deng–Zhang `arXiv:2610.21054v2`, §6 Thm. 6.1.

Gate manifests and evidence receipts live in [closed-geodesics-reference-gates.json](closed-geodesics-reference-gates.json) and [closed-geodesics-reference-gate-evidence.json](closed-geodesics-reference-gate-evidence.json).

## Building and Checking Locally

### Build with Lake

```powershell
# Requires elan and leanprover/lean4:v4.34.1 (see lean-toolchain)
lake exe cache get
lake build
```

The default library `HomotopyCrosses` in [lakefile.toml](lakefile.toml) (dependencies pinned in [lake-manifest.json](lake-manifest.json)) compiles all six Lean modules under `--trust=0`.

### Fresh Kernel Check & Signed Receipt Verification

```powershell
lake env leanchecker --fresh HomotopyCrossGateStatements
lake env leanchecker --fresh HomotopyCrossReferenceGate
```

The repository includes [closed-geodesics-kernel-check.py](closed-geodesics-kernel-check.py), [closed-geodesics-kernel-policy.json](closed-geodesics-kernel-policy.json), and [closed-geodesics-refgated-policy.json](closed-geodesics-refgated-policy.json), auditing 21 Kernel-Only endpoints and 7 Reference-Gated headline endpoints under `--trust=0` and `leanchecker --fresh` (Proof Engine Infrastructure: SSRN Scholarly Paper 7237460, DOI `10.2139/ssrn.7237460`).

## License and Citation

- **Lean formalization and verification scripts:** [MIT License](LICENSE).
- **Manuscript (`paper.tex`, `Closed-Geodesics-on-Homotopy-Rank-One-Spaces.pdf`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Citation metadata:** See [CITATION.cff](CITATION.cff).
