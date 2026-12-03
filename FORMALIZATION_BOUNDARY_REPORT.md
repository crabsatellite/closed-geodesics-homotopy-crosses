# Formalization Boundary Report: Closed Geodesics on Homotopy CROSSes and Simply Connected Mod-2 Homology Spheres

## 1. Scope and Trust Architecture

This repository formalizes the Lean 4 architecture for `Theorem 1.1` (answering Open Question 1 in Section 7 of Chen–Deng–Zhang, `arXiv:2610.21054v2`) and `Appendix A` (`Theorem A.1`): every closed smooth manifold $M$ homotopy equivalent to a simply connected compact rank-one symmetric space (`CROSS`) — $S^n$ ($n \ge 2$), $\mathbb{C}P^m$ ($m \ge 1$, via $\mathbb{C}P^1 \cong S^2$ and dedicated projective Lean corollaries for $m \ge 2$), $\mathbb{H}P^m$ ($m \ge 1$, via $\mathbb{H}P^1 \cong S^4$ and dedicated projective Lean corollaries for $m \ge 2$), or $\mathbb{O}P^2$ — as well as any simply connected closed smooth mod-$2$ homology $n$-sphere ($n \ge 2$), admits infinitely many geometrically distinct prime closed $g$-geodesics under every smooth Riemannian metric $g$ (without nondegeneracy or pinching hypotheses, and allowing exotic smooth structures).

The formalization enforces a strict two-layer separation:

1. **Kernel-Only Newly Proved Core (`[propext, Classical.choice, Quot.sound]` subsets only, zero `sorryAx`):**
   Every newly introduced geometric, homological, algebraic, and analytic reduction on the target manifold $(M, g)$ is proved inside the Lean 4 kernel without custom axioms. In particular, the scalar Fekete common-limit and threshold-band lemma (`criticalLevelAndThresholdBands`, matching the audited Atlas kernel receipt `homotopy-sphere-critical-level-bands` at `scope_sha256` `55170238c0952c46ffacde2dc63d3e0dd35eced9b7810ef488c9bf6b646ac5f9`, Atlas `git_head` `d7cdb5eec63c3b9889749c829397edeea399732e`) is **only one scalar component** alongside our full target-metric `𝔽₂` unit recovery, degree-independent filling compensation, integral-to-mod-2 GH naturality upgrade, diagonal primitivity arithmetic, Mayer–Vietoris finite-cover induction, projective model quadratic/Chebyshev algebra, and equivariant Borel pullback.
2. **Source-Locked Reference Gates (6 isolated axioms in `HomotopyCrossReferenceGate.lean`):**
   Each external upstream theorem is isolated as a pure `Prop` specification in [`HomotopyCrossGateStatements.lean`](HomotopyCrossGateStatements.lean) (SHA-256 `fdcad186c81a92d856f2ff9d6e75a8372789bcbadcd4548432c146046e91566b`, zero axioms), instantiated in [`HomotopyCrossReferenceGate.lean`](HomotopyCrossReferenceGate.lean), and source-locked in [`closed-geodesics-reference-gates.json`](closed-geodesics-reference-gates.json) and [`closed-geodesics-reference-gate-evidence.json`](closed-geodesics-reference-gate-evidence.json).

---

## 2. Kernel-Only Correspondence and Axiom Inventory (21 Audited Declarations)

All 21 audited Kernel-Only declarations compile under `--trust=0`, pass `leanchecker --fresh`, and depend exclusively on subsets of `{propext, Classical.choice, Quot.sound}`:

| Manuscript Argument / Component | Lean Module & Declaration | Kernel Axioms |
| --- | --- | --- |
| Prime closed-geodesic image infinitude $\leftrightarrow$ pairwise-distinct sequence | [`HomotopyCrossCarriers.lean`](HomotopyCrossCarriers.lean) — `HomotopyCrossGeodesics.hasInfinitelyManyPrimeClosedGeodesicImages_iff_seq` | `[propext, Classical.choice, Quot.sound]` |
| Standard unit $n$-sphere connectedness ($n \ge 1$) | [`HomotopyCrossGateStatements.lean`](HomotopyCrossGateStatements.lean) — `HomotopyCrossGeodesics.connectedSpace_sphereSpace` | `[propext, Classical.choice, Quot.sound]` |
| Odd-indexed equivariant class gap $\lambda_{j+1} - \lambda_j = 2\nu$ | [`HomotopyCrossCarriers.lean`](HomotopyCrossCarriers.lean) — `HomotopyCrossGeodesics.CrossModel.oddClassDeg_step` | `[propext, Quot.sound]` |
| Target GH power degree formula $\deg(\theta^{\circledast r}) = e + (r-1)\nu$ | [`HomotopyCrossCarriers.lean`](HomotopyCrossCarriers.lean) — `HomotopyCrossGeodesics.CrossModel.ghPowerDeg_eq` | `[propext, Classical.choice, Quot.sound]` |
| Fekete common limit $\mu$ & two-sided critical/threshold bands (CDZ v2 Lemma 2.12 Step 4 / Prop. 2.13) | [`HomotopyCrossCriticalBands.lean`](HomotopyCrossCriticalBands.lean) — `HomotopyCrossGeodesics.criticalLevelAndThresholdBands` | `[propext, Classical.choice, Quot.sound]` |
| Degree-independent length-compensation gap $c_r - t_r \le c_1$ | [`HomotopyCrossCriticalBands.lean`](HomotopyCrossCriticalBands.lean) — `HomotopyCrossGeodesics.critLevel_sub_threshold_le_c1` | `[propext, Classical.choice, Quot.sound]` |
| Positive asymptotic slope $\chi = \mu / \nu > 0$ from polygonal lower bound | [`HomotopyCrossCriticalBands.lean`](HomotopyCrossCriticalBands.lean) — `HomotopyCrossGeodesics.slope_pos_of_polygonal_bound` | `[propext, Classical.choice, Quot.sound]` |
| Two-column based-loop spectral window $\|c(\xi) - \chi \deg \xi\| \le C_{\text{based}}$ | [`HomotopyCrossCriticalBands.lean`](HomotopyCrossCriticalBands.lean) — `HomotopyCrossGeodesics.basedSpectralWindow` | `[propext, Classical.choice, Quot.sound]` |
| Mod-2 GH naturality $(\Omega f)^*(\alpha \circledast \beta) = (\Omega f)^*\alpha \circledast (\Omega f)^*\beta$ from integral/$\mathbb{Z}_{(2)}$ UCT lift | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.ghProduct_pullback_mod2_of_integral_lift` | *(none)* |
| Sphere diagonal primitivity $(2k+1 : \mathbb{F}_2) = 1$ ($\beta \cap v^{2k+1} = v^{2k}$) | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.sphere_diagonal_odd_coeff_mod2` | `[propext, Quot.sound]` |
| Projective/Cayley degree inequality $2e < \nu$ for $\mathbb{C}P^m, \mathbb{H}P^m$ ($m \ge 2$), $\mathbb{O}P^2$ | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.projective_twice_e_lt_nu` | `[propext, Quot.sound]` |
| Arithmetic exclusion of nontrivial positive splits of $\nu$ | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.no_positive_split_of_nu` | `[propext, Classical.choice, Quot.sound]` |
| Target-metric degree-$0$ unit recovery $[D_T^R(Y_r)] = [1]$ (CDZ v2 Lemma 2.16) | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.FilteredF2LoopComplex.rightCut_unit_recovery` | `[propext, Classical.choice, Quot.sound]` |
| Target-metric degree-independent filling bound $D_\ell$ across all degrees $j$ from $0 \le b < \nu$ only (CDZ v2 Prop. 2.18) | [`HomotopyCrossDegreeCompensation.lean`](HomotopyCrossDegreeCompensation.lean) — `HomotopyCrossGeodesics.FilteredF2LoopComplex.uniformFilling_of_fixedDegreeBounds` | `[propext, Classical.choice, Quot.sound]` |
| Binary filtered Mayer–Vietoris step preserving slope $\chi$ (CDZ v2 Lemma 3.1) | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.filteredMayerVietoris_step` | `[propext, Classical.choice, Quot.sound]` |
| Finite-cover Mayer–Vietoris induction on free-loop sublevels (CDZ v2 Cor. 3.2) | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.filteredMayerVietoris_finCover` | `[propext, Classical.choice, Quot.sound]` |
| Constant-loop section projection $\mathrm{id} + i_* \circ ev_{0*}$ over $\mathbb{F}_2$ | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.constantLoopProjection_splitting` | `[propext, Quot.sound]` |
| Length-to-root-energy sublevel transfer $X_a = \{F < a\}$ yielding CDZ Thm. 6.1 Conditions (1)–(2) (CDZ v2 Cor. 3.4) | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.length_to_rootEnergy_conditions_one_two` | `[propext, Classical.choice, Quot.sound]` |
| Free rank-2 splitting $S[X]/(X^2 + bX + c) \cong S \oplus hS$ ($\mathbb{C}P^m, \mathbb{H}P^m, \mathbb{O}P^2$) | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.monicQuadratic_splitting` | `[propext, Classical.choice, Quot.sound]` |
| $\mathbb{F}_2$ polynomial identity $Q_j(a, h(h+a)) = \sum_{i=0}^j h^i(h+a)^{j-i}$ (CDZ v2 Thm. 5.1) | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.chebyshevQ_eq_sum_mod2` | `[propext, Classical.choice, Quot.sound]` |
| Equivariant Borel cohomology pullback transferring Conditions (3)–(5) to target $M$ | [`HomotopyCrossFreeLoopAndEquivariant.lean`](HomotopyCrossFreeLoopAndEquivariant.lean) — `HomotopyCrossGeodesics.equivariantBorel_pullback_conditions_three_four_five` | `[propext, Quot.sound]` |

---

## 3. Source-Locked Reference Gates (6 Declared Axioms) and Verification Status

Each Reference Gate axiom in [`HomotopyCrossReferenceGate.lean`](HomotopyCrossReferenceGate.lean) binds an exact `Prop` statement in [`HomotopyCrossGateStatements.lean`](HomotopyCrossGateStatements.lean) (`SHA-256 = fdcad186c81a92d856f2ff9d6e75a8372789bcbadcd4548432c146046e91566b`):

| Gate ID & Lean Axiom | Upstream Source, Version & Locator | Upstream Verification Status | Exact Role & Consumers |
| --- | --- | --- | --- |
| `RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY`<br>`rg_clivio_cor45_gh_naturality`<br>(`ClivioCor45GhNaturalityStatement`) | Clivio, *Naturality of the Goresky–Hingston coproduct*, `arXiv:2510.23812v1` (Oct 2025), Prop. 2.12 (`S2.ThmProp12`) & Cor. 4.3–4.5 (`S4.ThmProp3`, `S4.ThmProp5`) | **Unverified preprint** (not independently formalized in Lean; mod-2 UCT upgrade is Kernel-Only) | Supplies integral avoiding-stick / relative GH naturality on $\Omega f$ for a degree-$+1$ based map $f : M \to P$. Consumed by `cdzHypotheses_of_targetManifold_refGated` and all 7 endpoints. |
| `RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL`<br>`rg_cdz_model_cohomology_and_borel`<br>(`CdzModelCohomologyAndBorelStatement`) | James, *Ann. of Math.* 62 (1955); Eilenberg–Moore, *Comment. Math. Helv.* 40 (1966); Chen–Deng–Zhang, `arXiv:2610.21054v2` (28 Nov 2026), §2.3 Lemma 2.10 & Prop. 2.11, §4 Prop. 4.1 (`S4.Thmtheorem1`), §5 Thm. 5.1 (`S5.Thmtheorem1`) | **Mixed (James / Eilenberg–Moore published; CDZ v2 unverified preprint)** | Supplies model Borel package `P_mod` satisfying `EquivariantConditions K` and unfiltered $H^*(B\Gamma)$-linear pullback equivalence `BorelPullbackEquiv P_mod P_tgt`. Consumed by `cdzHypotheses_of_targetManifold_refGated` and all 7 endpoints. |
| `RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS`<br>`rg_cdz_prop28_target_cut`<br>(`CdzProp28TargetCutStatement`) | Chen–Deng–Zhang, `arXiv:2610.21054v2` (28 Nov 2026), §§2.1–2.2 Prop. 2.4 (`S2.Thmtheorem4`) & Prop. 2.8 (`S2.Thmtheorem8`), §2.4 Lemmas 2.13–2.15 & App. A | **Unverified preprint** | Supplies strong-$H^1$ filtered loop complex, cut-square packages `CutSquarePackage`, cap brackets, superadditivity, and polygonal lower bound on $(M, g)$. Consumed by `cdzHypotheses_of_targetManifold_refGated` and all 7 endpoints. |
| `RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING`<br>`rg_bmw_thm41_fixed_degree_filling`<br>(`BmwThm41FixedDegreeFillingStatement`) | Block–Manin–Weinberger, *Geom. Funct. Anal.* (2026), DOI `10.1007/s00039-026-00752-2` (`arXiv:2505.16907v2` §4 Thm. 4.1(ii); CDZ Lemma 2.17) | **Peer-reviewed & published** (unformalized in Lean; applied only to $0 \le b < \nu$) | Supplies fixed-degree filling constant $C_b$ for each fixed $b < \nu$. Consumed by `cdzHypotheses_of_targetManifold_refGated` and all 7 endpoints. |
| `RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE`<br>`rg_cdz_thm33_good_cover_bridge`<br>(`CdzThm33GoodCoverBridgeStatement`) | Chen–Deng–Zhang, `arXiv:2610.21054v2` (28 Nov 2026), §3 Thm. 3.3 & Cor. 3.4 (`S3.SS2`) | **Unverified preprint** | Supplies finite strong-convex good-cover local basepoint-shift pieces over $ev_0^{-1}V$ and energy-cutoff map targets fed into Kernel-Only Mayer–Vietoris & energy transfer. Consumed by `cdzHypotheses_of_targetManifold_refGated` and all 7 endpoints. |
| `RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION`<br>`rg_cdz_thm61_finite_prime_criterion`<br>(`CdzThm61FinitePrimeCriterionStatement`) | Chen–Deng–Zhang, `arXiv:2610.21054v2` (28 Nov 2026), §6 Thm. 6.1 (`S6.Thmtheorem1`) | **Unverified preprint** | Five-condition finite-prime contradiction criterion on $(M, g)$. Consumed by `infinitelyManyPrimeClosedGeodesics_of_targetHypothesis_refGated` and all 7 endpoints. |

### Explicitly Enforced Gate Prohibitions

None of the six reference gates asserts or hides any of the manuscript's target-metric contributions or the headline conclusion itself. In particular, all of the following are **excluded** from `closed-geodesics-reference-gates.json` and proved **Kernel-Only**:
- Degree-independent uniform filling $D_\ell$ on the target manifold (`uniformFilling_of_fixedDegreeBounds`);
- Degree-$0$ unit recovery $[D_T^R(Y_r)] = [1]$ on the target (`rightCut_unit_recovery`);
- Length-compensation inequality $c_r - t_r \le c_1$ (`critLevel_sub_threshold_le_c1`);
- Filtered Mayer–Vietoris induction & $\ell \to \sqrt{E}$ transfer on the target (`filteredMayerVietoris_finCover`, `length_to_rootEnergy_conditions_one_two`);
- Equivariant Borel cohomology pullback of $(W, W_0, w^{N_w}, U^{N_U}, X_{2j+1})$ to the target (`equivariantBorel_pullback_conditions_three_four_five`);
- Final infinitude of geometrically distinct prime closed geodesics (derived by assembling the verified hypotheses into Gate 6).

---

## 4. Reference-Gated Headline Endpoints (7 Audited Declarations)

All 7 endpoints in [`HomotopyCrossReferenceGate.lean`](HomotopyCrossReferenceGate.lean) depend **only** on `{propext, Classical.choice, Quot.sound}` plus the 6 `HomotopyCrossReferenceGate.rg_*` axioms (zero `sorryAx`):

1. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated` (unified $M \simeq P_K$ for $K \in \{S^n, \mathbb{C}P^m, \mathbb{H}P^m, \mathbb{O}P^2\}$)
2. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopySphere_refGated` ($S^n$, $n \ge 2$, including exotic smooth spheres)
3. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_standardSphere_refGated` (concrete sanity check on `SphereSpace n` via `ContinuousMap.HomotopyEquiv.refl`)
4. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyComplexProj_refGated` ($\mathbb{C}P^m$, $m \ge 2$)
5. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyQuaternionicProj_refGated` ($\mathbb{H}P^m$, $m \ge 2$)
6. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCayleyPlane_refGated` ($\mathbb{O}P^2$, $\dim = 16$)
7. `HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_mod2HomologySphere_refGated` (simply connected closed smooth mod-$2$ homology $n$-spheres, $n \ge 2$)

---

## 5. Mod-2 Homology Sphere Prior-Work Boundary

For simply connected closed smooth mod-$2$ homology $n$-spheres (allowing odd torsion in intermediate integral homology, such as Brieskorn or Moore-type examples), prior work already resolves infinitude of closed geodesics via rational/field homology methods in many regimes — notably Saneblidze (2011) on loop-space cohomology / rational and $\mathbb{F}_p$-acyclic models and Jones–McCleary (2016) on closed geodesics on manifolds whose rational/mod-$p$ loop cohomology satisfies Sullivan–Vigué-Poirrier / McCleary–Ziller criteria. Accordingly, the manuscript does **not** claim a new prime topological example in the odd-torsion class; rather, it provides a self-contained degree-$1$ `𝔽₂` / $\mathbb{Z}_{(2)}$-local Serre spectral sequence and Eilenberg–Moore transport proof placing all simply connected mod-$2$ homology spheres inside the exact same cut-operator and Theorem 6.1 pipeline.

---

## 6. Remaining Upstream Obligations for Full Unconditional Kernel-Only Closure

Converting the 6 Reference Gates into an unconditional Kernel-Only proof in Lean 4 would require formalizing in Mathlib:
1. Smooth $H^1$ free-loop space Banach/Hilbert manifold analysis, the Palais–Smale condition, and the Gromoll–Meyer / Hinge / Lusternik–Schnirelmann finite-prime contradiction criterion (CDZ §6 Theorem 6.1);
2. Singular strong-$H^1$ loop-chain complexes, barycentric subdivision, and finite-diagram cut/square operators (`Prop. 2.4`, `Prop. 2.8`, `App. A`) plus the polygonal lower bound (`Lemma 2.15`);
3. Avoiding-stick / Goresky–Hingston integral coproduct naturality on manifolds (`Clivio Prop. 2.12, Cor. 4.3–4.5`);
4. Quantitative based-loop homotopy/rational-homotopy filling bounds (`BMW Thm. 4.1(ii)` in fixed degree $b$);
5. Strong-convex good-cover basepoint-shift homotopy equivalences on $ev_0^{-1}(V)$ (`CDZ §3 Thm. 3.3–Cor. 3.4`);
6. Eilenberg–Moore and Borel $O(2)/SO(2)$ spectral sequence computations (`James 1955`, `EM 1966`, `CDZ §§4–5`).

---

## 7. Signed Verification Policies and Toolchain Pinning

- **Lean toolchain:** `leanprover/lean4:v4.34.1` (`lean.exe` SHA-256 `fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b`, `leanchecker.exe` SHA-256 `1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f`).
- **Mathlib revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Kernel-Only policy:** [`closed-geodesics-kernel-policy.json`](closed-geodesics-kernel-policy.json) (`trust_mode: "kernel-only"`, 21 endpoints).
- **Reference-Gated policy:** [`closed-geodesics-refgated-policy.json`](closed-geodesics-refgated-policy.json) (`trust_mode: "deterministic-command"`, 6 gates, 7 headline endpoints).
- **Verification Infrastructure:** Signed receipts managed via Proof Engine Infrastructure (SSRN Scholarly Paper 7237460, DOI `10.2139/ssrn.7237460`) using lease-protected `run_or_reuse_verification` and verification-only `verify_verification_receipt`.
