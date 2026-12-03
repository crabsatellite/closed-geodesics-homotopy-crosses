import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Analysis.Normed.Module.Connected
import HomotopyCrossCarriers
import HomotopyCrossCriticalBands
import HomotopyCrossDegreeCompensation
import HomotopyCrossFreeLoopAndEquivariant

/-!
# Source-Locked Specifications for External Reference Gates (Zero Axioms)

This module contains **zero axioms** (`Prop` definitions only) and belongs
to the `KERNEL_ONLY_MODULES` build slice. It specifies the six audited
external theorems required to connect our Kernel-Only target-metric
construction to the full geometric theorem on compact smooth homotopy CROSSes
and simply connected mod-2 homology spheres:

1. `ClivioCor45GhNaturalityStatement` (`RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY`)
2. `CdzProp28TargetCutStatement` (`RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS`)
3. `BmwThm41FixedDegreeFillingStatement` (`RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING`)
4. `CdzModelCohomologyAndBorelStatement` (`RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL`)
5. `CdzThm33GoodCoverBridgeStatement` (`RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE`)
6. `CdzThm61FinitePrimeCriterionStatement` (`RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION`)

**Explicit Gate Prohibition:** None of the gates below asserts uniform
(degree-independent) filling on the target manifold, degree-0 unit recovery
on the target, `c_r - t_r ≤ c_1` compensation, filtered Mayer–Vietoris
induction on the target, equivariant pullback of `(W, W₀, w^{N_w}, U^{N_U}, X_{2j+1})`,
or final infinitude of closed geodesics on the target. Those are all proved
in our Kernel-Only modules.
-/

open Bundle Set Manifold CategoryTheory
open scoped ContDiff Topology ContinuousMap

namespace HomotopyCrossGeodesics

/-- For `n ≥ 1`, the standard unit `n`-sphere `SphereSpace n` is connected (`Kernel-Only`). -/
theorem connectedSpace_sphereSpace {n : ℕ} (hn : 1 ≤ n) : ConnectedSpace (SphereSpace n) := by
  refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    finrank_euclideanSpace_fin]
  exact Nat.cast_lt.mpr (by omega : 1 < n + 1)

/-! ## Gate Input Predicates on Closed Smooth Manifolds -/

/-- Topological classification input for a closed (compact, Hausdorff, second-countable,
connected, boundaryless smooth) `K.dim`-manifold `M`:
- `ofHomotopyEquiv`: `M` is homotopy equivalent (`M ≃ₕ K.ModelSpace`) to the
  standard `CROSS` model (`S^n`, `ℂP^m`, `ℍP^m`, or `𝕆P^2`);
- `ofMod2HomologySphere`: `K = CrossModel.sphere n hn`, `M` is simply connected,
  and `H_k(M; 𝔽₂) ≅ H_k(S^n; 𝔽₂)` in every degree `k : ℕ`. -/
inductive TargetManifoldHypothesis
    (M : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] :
    CrossModel → Prop
  | ofHomotopyEquiv {K : CrossModel} (hequiv : M ≃ₕ K.ModelSpace) :
      TargetManifoldHypothesis M K
  | ofMod2HomologySphere {n : ℕ} (hn : 2 ≤ n) [SimplyConnectedSpace M]
      (hhom : ∀ k : ℕ,
        Nonempty
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M) ≅
           ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (SphereSpace n)))) :
      TargetManifoldHypothesis M (CrossModel.sphere n hn)

/-- Upstream data produced on a target `(M, g)` by CDZ v2 Proposition 2.8,
Proposition 2.4, and Lemmas 2.13–2.15 (WITHOUT assuming uniform filling,
unit recovery, or `c_r - t_r ≤ c_1`). -/
structure TargetCutInfrastructure (K : CrossModel) where
  L : FilteredF2LoopComplex
  c : ℕ → ℝ
  cu_seq : ℕ → ℝ
  t : ℕ → ℝ
  cu : ℝ
  κ : ℝ
  ε : ℝ
  r0 : ℝ
  hκ_nonneg : 0 ≤ κ
  hε_pos : 0 < ε
  hε_lt : 4 * ε < 1
  hr0_pos : 0 < r0
  hcu_nonneg : 0 ≤ cu
  hc0 : c 0 = 0
  hc_nonneg : ∀ r, 0 ≤ c r
  hc_subadd : Subadditive c
  hcu_bracket : ∀ k, c k ≤ cu_seq k ∧ cu_seq k ≤ c k + cu
  ht_bracket : ∀ k, c k ≤ t (k + 1) ∧ t (k + 1) ≤ c k + cu
  ht_superadd : ∀ r s, 0 < r → 0 < s → t r + t s - κ ≤ t (r + s)
  hc_poly : ∀ r, 0 < r → r0 * (K.nu : ℝ) / K.dim ≤ c r / r
  Yr : ∀ (r : ℕ), 1 ≤ r → L.C (r * K.nu)
  hYr_cyc : ∀ (r : ℕ) (hr : 1 ≤ r), L.IsCycle (Yr r hr)
  hYr_supp : ∀ (r : ℕ) (hr : 1 ≤ r), L.suppLt (Yr r hr) (c r + ε)
  hYr_nonbd : ∀ (r : ℕ) (hr : 1 ≤ r), ¬ L.IsBoundary (Yr r hr)
  pkg : ∀ (r : ℕ) (hr : 1 ≤ r),
    L.CutSquarePackage r (r * K.nu - (K.dim - 1)) (r * K.nu) (t r - ε) κ
  conn_coeff : ∀ (r : ℕ) (hr : 1 ≤ r), ZMod 2
  hRight_conn : ∀ (r : ℕ) (hr : 1 ≤ r),
    L.Homologous
      ((pkg r hr).cutR (cast (congrArg L.C (by omega : r * K.nu = 0 + r * K.nu)) (Yr r hr)))
      (conn_coeff r hr • L.one)
  hLeft_prod : ∀ (r : ℕ) (hr : 1 ≤ r),
    L.Homologous
      (cast (congrArg L.C (by ring : r * K.nu + K.nu = (r + 1) * K.nu))
        (L.mul (Yr r hr)
          ((pkg r hr).cutL (cast (congrArg L.C (by ring : (r + 1) * K.nu = K.nu + r * K.nu))
            (Yr (r + 1) (by omega))))))
      (Yr (r + 1) (by omega))
  hRight_supp : ∀ (r : ℕ) (hr : 1 ≤ r),
    L.suppLt
      ((pkg r hr).cutR (cast (congrArg L.C (by omega : r * K.nu = 0 + r * K.nu)) (Yr r hr)) +
        L.one)
      (c 1 + κ + 2 * ε)

/-- Good-cover free-loop bridge data produced on `(M, g)` by CDZ v2 Theorem 3.3
from based-loop uniform filling `D_ell` and the two-column spectral window `(χ, C_based)`. -/
structure GoodCoverFreeLoopBridge (K : CrossModel) (D_ell χ C_based : ℝ) where
  coverLen : ℕ
  pieces : Fin (coverLen + 1) → FilteredSublevelPackage
  pieces_chi : ∀ k, (pieces k).chi = χ
  pieces_betti : ∀ k, (pieces k).bettiBound ≤ 1
  H_rel_energy : ℝ → ℕ → Type
  H_rel_add : ∀ a j, AddCommGroup (H_rel_energy a j)
  H_rel_mod : ∀ a j, Module (ZMod 2) (H_rel_energy a j)
  incE : ∀ {a b j}, a ≤ b → H_rel_energy a j →ₗ[ZMod 2] H_rel_energy b j
  toTotE : ∀ a j, H_rel_energy a j →ₗ[ZMod 2] (pieces ⟨0, Nat.zero_lt_succ _⟩).H_tot j
  h_fill_E : ∀ (a : ℝ) (j : ℕ) (x : H_rel_energy a j),
    toTotE a j x = 0 →
      incE (show a ≤ a + ((pieces ⟨0, Nat.zero_lt_succ _⟩).D + 1) by
        linarith [(pieces ⟨0, Nat.zero_lt_succ _⟩).D_pos]) x = 0
  h_below_E : ∀ (a : ℝ) (j : ℕ),
    a < χ * j - ((pieces ⟨0, Nat.zero_lt_succ _⟩).Csp + 1) →
      ∀ x : H_rel_energy a j, toTotE a j x = 0
  h_above_E : ∀ (a : ℝ) (j : ℕ),
    χ * j + ((pieces ⟨0, Nat.zero_lt_succ _⟩).Csp + 1) < a →
      Function.Surjective (toTotE a j)

attribute [instance] GoodCoverFreeLoopBridge.H_rel_add GoodCoverFreeLoopBridge.H_rel_mod

/-! ## The Six Source-Locked External Reference Gate Propositions -/

/-- Integral avoiding-stick / GH coproduct naturality data on a degree-`+1`
based map `f : M → P` into a simply connected `CROSS` model `K`, as supplied
by Clivio (`arXiv:2510.23812v1`, Prop. 2.12 & Cor. 4.3–4.5) together with
torsion-free / `ℤ_{(2)}`-local UCT lifting. -/
structure ClivioIntegralTransportData where
  HM : Type
  HP : Type
  OutM : Type
  OutP : Type
  CohM : Type
  CohP : Type
  OutCohM : Type
  OutCohP : Type
  f_star : HM → HP
  f_out_star : OutM → OutP
  f_pull : CohP → CohM
  f_out_pull : OutCohP → OutCohM
  HM_int : Type
  HP_int : Type
  OutM_int : Type
  OutP_int : Type
  f_star_int : HM_int → HP_int
  f_out_star_int : OutM_int → OutP_int
  redH_M : HM_int → HM
  redH_P : HP_int → HP
  redOut_M : OutM_int → OutM
  redOut_P : OutP_int → OutP
  coprod_int_M : HM_int → OutM_int
  coprod_int_P : HP_int → OutP_int
  coprod_M : HM → OutM
  coprod_P : HP → OutP
  pairM : OutCohM → OutM → ZMod 2
  pairP : OutCohP → OutP → ZMod 2
  pairHM : CohM → HM → ZMod 2
  pairHP : CohP → HP → ZMod 2
  extProdM : CohM → CohM → OutCohM
  extProdP : CohP → CohP → OutCohP
  ghM : CohM → CohM → CohM
  ghP : CohP → CohP → CohP
  h_red_surj : Function.Surjective redH_M
  h_red_comm_H : ∀ x, redH_P (f_star_int x) = f_star (redH_M x)
  h_red_comm_Out : ∀ y, redOut_P (f_out_star_int y) = f_out_star (redOut_M y)
  h_coprod_red_M : ∀ x, coprod_M (redH_M x) = redOut_M (coprod_int_M x)
  h_coprod_red_P : ∀ x, coprod_P (redH_P x) = redOut_P (coprod_int_P x)
  h_clivio_int : ∀ x, f_out_star_int (coprod_int_M x) = coprod_int_P (f_star_int x)
  h_ext_nat : ∀ a b, f_out_pull (extProdP a b) = extProdM (f_pull a) (f_pull b)
  h_pair_nat_H : ∀ c z, pairHM (f_pull c) z = pairHP c (f_star z)
  h_pair_nat_Out : ∀ c w, pairM (f_out_pull c) w = pairP c (f_out_star w)
  h_gh_def_M : ∀ a b z, pairHM (ghM a b) z = pairM (extProdM a b) (coprod_M z)
  h_gh_def_P : ∀ a b z, pairHP (ghP a b) z = pairP (extProdP a b) (coprod_P z)
  h_pair_ext : ∀ c₁ c₂, (∀ z, pairHM c₁ z = pairHM c₂ z) → c₁ = c₂

/-- **Gate 1 (`RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY`)**:
Clivio, *Naturality of the Goresky–Hingston coproduct*, `arXiv:2510.23812v1`
(October 2025), Proposition 2.12 and Corollaries 4.3–4.5 (unverified preprint).
For any target manifold satisfying `TargetManifoldHypothesis I M K`, supplies
the integral avoiding-stick / relative GH coproduct naturality data on `Ω f`
from which `ghProduct_pullback_mod2_of_integral_lift` derives mod-2 GH
cohomology product naturality `(Ω f)^*(α ⊛ β) = (Ω f)^* α ⊛ (Ω f)^* β`. -/
def ClivioCor45GhNaturalityStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M],
    TargetManifoldHypothesis M K →
    Nonempty ClivioIntegralTransportData

/-- **Gate 2 (`RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL`)**:
James (1955, *Ann. of Math.*), Eilenberg–Moore (1966), and Chen–Deng–Zhang
`arXiv:2610.21054v2` (28 Nov 2026), §2.3 Lemma 2.10 & Prop 2.11, §4 Prop 4.1,
§5 Thm 5.1 (mixed: James/EM published; CDZ v2 unverified preprint).
Supplies on the standard model `K` the `RelativeBorelPackage` satisfying
`EquivariantConditions K` together with the unfiltered graded `H^*(BΓ)`-linear
pullback equivalence `BorelPullbackEquiv P_mod P_tgt` induced by `f`. -/
def CdzModelCohomologyAndBorelStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M],
    TargetManifoldHypothesis M K →
    ∃ (P_mod P_tgt : RelativeBorelPackage)
      (_eqv : BorelPullbackEquiv P_mod P_tgt),
      Nonempty (P_mod.EquivariantConditions K)

/-- **Gate 3 (`RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS`)**:
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §§2.1–2.2 Prop 2.4 & Prop 2.8,
§2.4 Lemmas 2.13–2.15 & Appendix A (unverified preprint), instantiated on the
target Riemannian manifold `(M, g)` using the transported GH powers `θ^{⊛ r}`.
Produces ONLY the raw cut-square packages, brackets, superadditivity, and
polygonal lower bound (NOT `c_r - t_r ≤ c_1`, unit recovery, or uniform filling). -/
def CdzProp28TargetCutStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M)
    (d : ClivioIntegralTransportData),
    TargetManifoldHypothesis M K →
    (∀ a b : d.CohP, d.f_pull (d.ghP a b) = d.ghM (d.f_pull a) (d.f_pull b)) →
    Nonempty (TargetCutInfrastructure K)

/-- **Gate 4 (`RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING`)**:
Block–Manin–Weinberger, *Geom. Funct. Anal.* (2026), DOI `10.1007/s00039-026-00752-2`
(`arXiv:2505.16907v2` §4 Theorem 4.1(ii); CDZ Lemma 2.17) — **published & peer-reviewed**.
For any closed smooth simply connected Riemannian manifold and **each fixed degree** `b`,
every globally null-homologous `b`-cycle in `Ω^{<a}` admits a filling in `Ω^{<a + C_b}`
for a degree-dependent constant `C_b > 0`. -/
def BmwThm41FixedDegreeFillingStatement : Prop :=
  ∀ (L : FilteredF2LoopComplex) (b : ℕ),
    ∃ Cb : ℝ, L.HasDegreeFillingBound b Cb

/-- **Gate 5 (`RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE`)**:
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §3 Theorem 3.3 & Corollary 3.4
(unverified preprint).
Given a closed smooth Riemannian manifold `(M, g)` whose based-loop complex satisfies
uniform filling `D_ell` and a two-column spectral window `(χ, C_based)`, a finite
strong-convex good cover transfers these bounds to local pieces `ev_0^{-1} V` and
sublevel projections ready for Mayer–Vietoris and `F = √E` reparametrization. -/
def CdzThm33GoodCoverBridgeStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M)
    (D_ell χ C_based : ℝ),
    0 < D_ell → 0 < χ → 0 ≤ C_based →
    TargetManifoldHypothesis M K →
    Nonempty (GoodCoverFreeLoopBridge K D_ell χ C_based)

/-- **Gate 6 (`RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION`)**:
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §6 Theorem 6.1 (unverified preprint).
Any closed smooth Riemannian manifold `(M, g)` of dimension `≥ 2` satisfying the
five filtered-energy and equivariant Borel hypotheses `(1)–(5)` has infinitely many
geometrically distinct prime closed `g`-geodesics. -/
def CdzThm61FinitePrimeCriterionStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M),
    Nonempty (CdzTheorem61Hypotheses K) →
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 K.dim) g

end HomotopyCrossGeodesics

#print axioms HomotopyCrossGeodesics.hasInfinitelyManyPrimeClosedGeodesicImages_iff_seq
#print axioms HomotopyCrossGeodesics.connectedSpace_sphereSpace
#print axioms HomotopyCrossGeodesics.CrossModel.oddClassDeg_step
#print axioms HomotopyCrossGeodesics.CrossModel.ghPowerDeg_eq
#print axioms HomotopyCrossGeodesics.TargetManifoldHypothesis
#print axioms HomotopyCrossGeodesics.CdzProp28TargetCutStatement
#print axioms HomotopyCrossGeodesics.CdzThm61FinitePrimeCriterionStatement
