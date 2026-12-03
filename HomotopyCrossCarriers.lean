import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Max

/-!
# Concrete Carriers for Closed Geodesics on Homotopy CROSSes

This module defines:
1. Smooth Riemannian manifolds, closed curves, loop energy, nonconstant prime
   closed geodesics, and geometric images using Mathlib's `ContMDiffRiemannianMetric`
   and `mfderiv`.
2. The four compact rank-one symmetric space (`CROSS`) model families
   (`S^n`, `ℂP^m`, `ℍP^m`, `𝕆P^2`) and their exact homological/equivariant
   degree parameters `(n, e, ν, N_w, N_U, oddGap)`.
3. Concrete filtered `𝔽₂` loop-chain complex, cochain vanishing thresholds,
   finite-diagram cut-square packages (CDZ v2 Proposition 2.8), and the five
   hypotheses of CDZ v2 Theorem 6.1.
4. Kernel-only arithmetic invariants for `CrossModel` and the equivalence
   between infinitely many geometric images and a pairwise-distinct sequence.
-/

open Bundle Set Manifold
open scoped ContDiff Topology

noncomputable section

namespace HomotopyCrossGeodesics

/-! ## 1. Smooth Riemannian Manifolds and Prime Closed Geodesics -/

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth Riemannian metric on `M`. -/
abbrev SmoothMetric (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)

/-- Smooth `1`-periodic closed curve on `M`. -/
def IsSmoothClosedCurve (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, γ (t + 1) = γ t

/-- Squared speed `|γ'(t)|_g^2` at parameter `t`. -/
def speedSq (g : SmoothMetric I M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)

/-- Loop energy `E(γ) = ∫_0^1 |γ'(t)|_g^2 dt`. -/
def loopEnergy (g : SmoothMetric I M) (γ : ℝ → M) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, speedSq I g γ t

/-- Root energy `F(γ) = sqrt (E(γ))`. -/
def loopRootEnergy (g : SmoothMetric I M) (γ : ℝ → M) : ℝ :=
  Real.sqrt (loopEnergy I g γ)

/-- Smooth `1`-periodic variation of `γ` through smooth closed curves. -/
def IsSmoothClosedVariation (Hvar : ℝ → ℝ → M) (γ : ℝ → M) : Prop :=
  (∀ t, Hvar 0 t = γ t) ∧
  (∀ s, IsSmoothClosedCurve I (Hvar s)) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => Hvar p.1 p.2)

/-- Nonconstant constant-speed smooth closed `g`-geodesic: a nonconstant
smooth `1`-periodic curve with constant speed that is critical for `loopEnergy`
under every smooth `1`-periodic variation. -/
def IsClosedGeodesic (g : SmoothMetric I M) (γ : ℝ → M) : Prop :=
  IsSmoothClosedCurve I γ ∧
  (∃ s t : ℝ, γ s ≠ γ t) ∧
  (∃ v : ℝ, ∀ t : ℝ, speedSq I g γ t = v) ∧
  (∀ Hvar : ℝ → ℝ → M, IsSmoothClosedVariation I Hvar γ →
    deriv (fun s => loopEnergy I g (Hvar s)) 0 = 0)

/-- `k`-fold iteration `t ↦ γ(k * t)` of a `1`-periodic curve. -/
def iterateCurve (k : ℕ) (γ : ℝ → M) : ℝ → M :=
  fun t => γ ((k : ℝ) * t)

/-- A prime closed `g`-geodesic: cannot be expressed as a `k`-fold iterate
(`k ≥ 2`) of another closed `g`-geodesic. -/
def IsPrimeClosedGeodesic (g : SmoothMetric I M) (γ : ℝ → M) : Prop :=
  IsClosedGeodesic I g γ ∧
  ∀ (k : ℕ), 2 ≤ k → ∀ γ₀ : ℝ → M, IsClosedGeodesic I g γ₀ →
    (∀ t : ℝ, γ t = iterateCurve k γ₀ t) → False

/-- Geometric image of a closed curve `γ` in `M`. -/
def curveImage (γ : ℝ → M) : Set M :=
  Set.range γ

/-- Existence of infinitely many geometrically distinct prime closed `g`-geodesics. -/
def HasInfinitelyManyPrimeClosedGeodesicImages (g : SmoothMetric I M) : Prop :=
  ({ S : Set M | ∃ γ : ℝ → M, IsPrimeClosedGeodesic I g γ ∧ curveImage γ = S }).Infinite

/-- Sequence form is equivalent to the set-infinitude form (`Kernel-Only`). -/
theorem hasInfinitelyManyPrimeClosedGeodesicImages_iff_seq (g : SmoothMetric I M) :
    HasInfinitelyManyPrimeClosedGeodesicImages I g ↔
      ∃ γ : ℕ → ℝ → M,
        (∀ i, IsPrimeClosedGeodesic I g (γ i)) ∧
        Pairwise (fun i j => curveImage (γ i) ≠ curveImage (γ j)) := by
  constructor
  · intro hInf
    let f : ℕ ↪ { S : Set M | ∃ γ : ℝ → M, IsPrimeClosedGeodesic I g γ ∧ curveImage γ = S } :=
      hInf.natEmbedding
    have hf_mem : ∀ i : ℕ, ∃ γ : ℝ → M, IsPrimeClosedGeodesic I g γ ∧ curveImage γ = (f i : Set M) :=
      fun i => (f i).2
    choose γ hγ_prime hγ_img using hf_mem
    refine ⟨γ, hγ_prime, ?_⟩
    intro i j hij hEq
    apply hij
    apply f.injective
    apply Subtype.ext
    exact (hγ_img i).symm.trans (hEq.trans (hγ_img j))
  · rintro ⟨γ, hγ_prime, hpair⟩
    refine Set.infinite_of_injective_forall_mem (f := fun i => curveImage (γ i)) ?_ ?_
    · intro i j hEq
      by_contra hij
      exact hpair hij hEq
    · intro i
      exact ⟨γ i, hγ_prime i, rfl⟩

end Riemannian

/-! ## 2. Compact Rank-One Symmetric Space (CROSS) Model Parameters -/

/-- The four simply connected compact rank-one symmetric space (`CROSS`) model families
in CDZ v2 §7 Question 1. -/
inductive CrossModel : Type
  | sphere (n : ℕ) (hn : 2 ≤ n)
  | complexProj (m : ℕ) (hm : 2 ≤ m)
  | quaternionicProj (m : ℕ) (hm : 2 ≤ m)
  | cayleyPlane
  deriving DecidableEq

namespace CrossModel

/-- Dimension `n` of the model manifold. -/
def dim : CrossModel → ℕ
  | sphere n _ => n
  | complexProj m _ => 2 * m
  | quaternionicProj m _ => 4 * m
  | cayleyPlane => 16

/-- Base step `d` (`1` for spheres, `2` for `ℂP^m`, `4` for `ℍP^m`, `8` for `𝕆P^2`). -/
def stepDeg : CrossModel → ℕ
  | sphere n _ => n
  | complexProj _ _ => 2
  | quaternionicProj _ _ => 4
  | cayleyPlane => 8

/-- Lowest positive based-loop homology degree `e`. -/
def e : CrossModel → ℕ
  | sphere n _ => n - 1
  | complexProj _ _ => 1
  | quaternionicProj _ _ => 3
  | cayleyPlane => 7

/-- Periodicity degree `ν` of the Pontryagin generator `y`. -/
def nu : CrossModel → ℕ
  | sphere n _ => 2 * (n - 1)
  | complexProj m _ => 2 * m
  | quaternionicProj m _ => 4 * m + 2
  | cayleyPlane => 22

/-- Reflection Stiefel–Whitney annihilation exponent `N_w` (`w^{N_w} B_∞ = 0`). -/
def Nw : CrossModel → ℕ
  | sphere n _ => if n = 2 then 4 else n
  | complexProj m _ => 4 * m
  | quaternionicProj m _ => 8 * m
  | cayleyPlane => 24

/-- `O(2)`-lift torsion exponent `N_U` (`U^{N_U}` annihilates `W` lifts). -/
def Nu : CrossModel → ℕ
  | sphere n _ => if n = 2 then 2 else n
  | complexProj m _ => 2 * m
  | quaternionicProj m _ => 4 * m
  | cayleyPlane => 16

/-- Degree of the evaluation class `h = ev_0^* η`. -/
def evalDeg : CrossModel → ℕ
  | sphere n _ => n
  | complexProj _ _ => 2
  | quaternionicProj _ _ => 4
  | cayleyPlane => 8

/-- Degree of the `r`-th GH power `θ^{⊛ r}` (`r ≥ 1`): `r * ν - (dim - 1)`. -/
def ghPowerDeg (M : CrossModel) (r : ℕ) : ℕ :=
  r * M.nu - (M.dim - 1)

/-- Degree of the odd-indexed `R`-cohomology class `X_{2j+1}` (`j ≥ 0`). -/
def oddClassDeg (M : CrossModel) (j : ℕ) : ℕ :=
  M.e + 2 * j * M.nu

/-- Exact gap `λ_{r+2} - λ_r = 2 * ν` between consecutive odd-indexed classes. -/
def oddGap (M : CrossModel) : ℕ :=
  2 * M.nu

theorem two_le_dim (M : CrossModel) : 2 ≤ M.dim := by
  cases M with
  | sphere n hn => exact hn
  | complexProj m hm => dsimp [dim]; omega
  | quaternionicProj m hm => dsimp [dim]; omega
  | cayleyPlane => dsimp [dim]; decide

theorem e_pos (M : CrossModel) : 0 < M.e := by
  cases M with
  | sphere n hn => dsimp [e]; omega
  | complexProj m hm => dsimp [e]; omega
  | quaternionicProj m hm => dsimp [e]; omega
  | cayleyPlane => dsimp [e]; decide

theorem e_lt_nu (M : CrossModel) : M.e < M.nu := by
  cases M with
  | sphere n hn => dsimp [e, nu]; omega
  | complexProj m hm => dsimp [e, nu]; omega
  | quaternionicProj m hm => dsimp [e, nu]; omega
  | cayleyPlane => dsimp [e, nu]; decide

theorem nu_pos (M : CrossModel) : 0 < M.nu :=
  lt_trans M.e_pos M.e_lt_nu

theorem evalDeg_ge_two (M : CrossModel) : 2 ≤ M.evalDeg := by
  cases M with
  | sphere n hn => exact hn
  | complexProj m hm => dsimp [evalDeg]; omega
  | quaternionicProj m hm => dsimp [evalDeg]; omega
  | cayleyPlane => dsimp [evalDeg]; decide

theorem Nw_pos (M : CrossModel) : 0 < M.Nw := by
  cases M with
  | sphere n hn => dsimp [Nw]; split_ifs <;> omega
  | complexProj m hm => dsimp [Nw]; omega
  | quaternionicProj m hm => dsimp [Nw]; omega
  | cayleyPlane => dsimp [Nw]; decide

theorem Nu_pos (M : CrossModel) : 0 < M.Nu := by
  cases M with
  | sphere n hn => dsimp [Nu]; split_ifs <;> omega
  | complexProj m hm => dsimp [Nu]; omega
  | quaternionicProj m hm => dsimp [Nu]; omega
  | cayleyPlane => dsimp [Nu]; decide

theorem oddGap_pos (M : CrossModel) : 0 < M.oddGap := by
  dsimp [oddGap]
  have := M.nu_pos
  omega

theorem oddClassDeg_step (M : CrossModel) (j : ℕ) :
    M.oddClassDeg (j + 1) - M.oddClassDeg j = M.oddGap := by
  dsimp [oddClassDeg, oddGap]
  have h : 2 * (j + 1) * M.nu = 2 * j * M.nu + 2 * M.nu := by ring
  omega

theorem ghPowerDeg_eq (M : CrossModel) {r : ℕ} (hr : 1 ≤ r) :
    M.ghPowerDeg r = M.e + (r - 1) * M.nu := by
  cases M with
  | sphere n hn =>
      dsimp [ghPowerDeg, dim, e, nu]
      have : r * (2 * (n - 1)) = (n - 1) + (r - 1) * (2 * (n - 1)) + (n - 1) := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; ring
      omega
  | complexProj m hm =>
      dsimp [ghPowerDeg, dim, e, nu]
      have : r * (2 * m) = 1 + (r - 1) * (2 * m) + (2 * m - 1) := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; omega
      omega
  | quaternionicProj m hm =>
      dsimp [ghPowerDeg, dim, e, nu]
      have : r * (4 * m + 2) = 3 + (r - 1) * (4 * m + 2) + (4 * m - 1) := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; omega
      omega
  | cayleyPlane =>
      dsimp [ghPowerDeg, dim, e, nu]
      have : r * 22 = 7 + (r - 1) * 22 + 15 := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; omega
      omega

theorem ghPowerDeg_pos (M : CrossModel) {r : ℕ} (hr : 1 ≤ r) :
    0 < M.ghPowerDeg r := by
  rw [M.ghPowerDeg_eq hr]
  have := M.e_pos
  omega

end CrossModel

/-! ## 2b. Literal Topological Model Spaces (`S^n`, `ℂP^m`, `ℍP^m`, `𝕆P^2`) -/

section ModelSpaces

/-- Standard unit `n`-sphere `S^n ⊂ ℝ^{n+1}`. -/
abbrev SphereSpace (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Standard complex projective space `ℂP^m` as the quotient of `ℂ^{m+1} \ {0}`
by `ℂˣ` scaling, equipped with the quotient topology. -/
def ComplexProjSpace (m : ℕ) : Type :=
  Quot (fun u v : { z : Fin (m + 1) → ℂ // z ≠ 0 } => ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1)

instance (m : ℕ) : TopologicalSpace (ComplexProjSpace m) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- Standard quaternionic projective space `ℍP^m` as the quotient of `ℍ^{m+1} \ {0}`
by right `ℍˣ` scaling, equipped with the quotient topology. -/
def QuaternionicProjSpace (m : ℕ) : Type :=
  Quot (fun u v : { q : Fin (m + 1) → Quaternion ℝ // q ≠ 0 } =>
    ∃ c : Quaternion ℝ, c ≠ 0 ∧ ∀ i, u.1 i = v.1 i * c)

instance (m : ℕ) : TopologicalSpace (QuaternionicProjSpace m) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- Cayley–Dickson octonions `𝕆 = ℍ × ℍ` over `ℝ`. -/
abbrev OctonionR : Type := Quaternion ℝ × Quaternion ℝ

/-- Octonion conjugation `(a, b)^* = (a^*, -b)`. -/
def octConj (x : OctonionR) : OctonionR := (star x.1, -x.2)

/-- Cayley–Dickson multiplication `(a, b)(c, d) = (ac - d^* b, d a + b c^*)`. -/
def octMul (x y : OctonionR) : OctonionR :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- Squared Euclidean norm `|x|^2 = |a|^2 + |b|^2` on `𝕆`. -/
def octNormSq (x : OctonionR) : ℝ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- Standard Cayley projective plane `𝕆P^2` realized as the Jordan manifold of
trace-`1`, idempotent Hermitian `3 × 3` octonionic matrices in `𝔥₃(𝕆)`. -/
def CayleyPlaneSpace : Type :=
  { p : (Fin 3 → ℝ) × (Fin 3 → OctonionR) //
    let r := p.1; let x := p.2
    r 0 + r 1 + r 2 = 1 ∧
    r 0 ^ 2 + octNormSq (x 1) + octNormSq (x 2) = r 0 ∧
    r 1 ^ 2 + octNormSq (x 0) + octNormSq (x 2) = r 1 ∧
    r 2 ^ 2 + octNormSq (x 0) + octNormSq (x 1) = r 2 ∧
    (r 1 + r 2) • x 0 + octConj (octMul (x 1) (x 2)) = x 0 ∧
    (r 2 + r 0) • x 1 + octConj (octMul (x 2) (x 0)) = x 1 ∧
    (r 0 + r 1) • x 2 + octConj (octMul (x 0) (x 1)) = x 2 }

instance : TopologicalSpace CayleyPlaneSpace :=
  inferInstanceAs (TopologicalSpace (Subtype _))

namespace CrossModel

/-- Literal topological model space `P_K` associated to each `CrossModel`. -/
def ModelSpace : CrossModel → Type
  | sphere n _ => SphereSpace n
  | complexProj m _ => ComplexProjSpace m
  | quaternionicProj m _ => QuaternionicProjSpace m
  | cayleyPlane => CayleyPlaneSpace

instance (K : CrossModel) : TopologicalSpace K.ModelSpace := by
  cases K with
  | sphere n _ => dsimp [ModelSpace]; infer_instance
  | complexProj m _ => dsimp [ModelSpace]; infer_instance
  | quaternionicProj m _ => dsimp [ModelSpace]; infer_instance
  | cayleyPlane => dsimp [ModelSpace]; infer_instance

end CrossModel

end ModelSpaces

/-! ## 3. Filtered `𝔽₂` Loop-Chain Complex, Cut Packages, and CDZ Theorem 6.1 Data -/

/-- A filtered `𝔽₂` chain complex with graded concatenation (`*`) and a
degree-`0` unit cycle `one` whose left-multiplication prism `unitPrism`
preserves open length sublevels `< a`. -/
structure FilteredF2LoopComplex where
  C : ℕ → Type
  addCommGroup : ∀ k, AddCommGroup (C k)
  moduleF2 : ∀ k, Module (ZMod 2) (C k)
  d : ∀ k, C (k + 1) →ₗ[ZMod 2] C k
  dd : ∀ k (x : C (k + 2)), d k (d (k + 1) x) = 0
  suppLt : ∀ {k}, C k → ℝ → Prop
  suppLt_zero : ∀ k {a : ℝ}, 0 < a → suppLt (0 : C k) a
  suppLt_add : ∀ {k} {x y : C k} {a : ℝ}, suppLt x a → suppLt y a → suppLt (x + y) a
  suppLt_mono : ∀ {k} {x : C k} {a b : ℝ}, a ≤ b → suppLt x a → suppLt x b
  suppLt_nonpos_eq_zero : ∀ {k} {x : C k} {a : ℝ}, suppLt x a → a ≤ 0 → x = 0
  mul : ∀ {i j}, C i → C j → C (i + j)
  mul_zero_right : ∀ {i j} (x : C i), mul x (0 : C j) = 0
  mul_add_left : ∀ {i j} (x₁ x₂ : C i) (y : C j), mul (x₁ + x₂) y = mul x₁ y + mul x₂ y
  mul_add_right : ∀ {i j} (x : C i) (y₁ y₂ : C j), mul x (y₁ + y₂) = mul x y₁ + mul x y₂
  mul_leibniz : ∀ {i j} (x : C (i + 1)) (y : C (j + 1)),
    d (i + j + 1) (cast (congrArg C (by omega : (i + 1) + (j + 1) = (i + j + 1) + 1)) (mul x y)) =
      cast (congrArg C (by omega : i + (j + 1) = i + j + 1)) (mul (d i x) y) +
      cast (congrArg C (by omega : (i + 1) + j = i + j + 1)) (mul x (d j y))
  mul_leibniz_zero_left : ∀ {j} (x : C 0) (y : C (j + 1)),
    d j (cast (congrArg C (by omega : 0 + (j + 1) = j + 1)) (mul x y)) =
      cast (congrArg C (by omega : 0 + j = j)) (mul x (d j y))
  mul_leibniz_zero_right : ∀ {i} (x : C (i + 1)) (y : C 0),
    d i (cast (congrArg C (by omega : (i + 1) + 0 = i + 1)) (mul x y)) =
      cast (congrArg C (by omega : i + 0 = i)) (mul (d i x) y)
  mul_suppLt : ∀ {i j} {x : C i} {y : C j} {a b : ℝ},
    suppLt x a → suppLt y b → suppLt (mul x y) (a + b)
  one : C 0
  one_suppLt : ∀ {a : ℝ}, 0 < a → suppLt one a
  unitPrism : ∀ {k}, C k → C (k + 1)
  unitPrism_suppLt : ∀ {k} {z : C k} {a : ℝ}, suppLt z a → suppLt (unitPrism z) a
  unitPrism_boundary_cycle : ∀ {k} (z : C k),
    (∀ (k' : ℕ) (hk : k = k' + 1), d k' (cast (congrArg C hk) z) = 0) →
    d k (unitPrism z) = cast (congrArg C (by omega)) (mul one z) + z

attribute [instance] FilteredF2LoopComplex.addCommGroup FilteredF2LoopComplex.moduleF2

namespace FilteredF2LoopComplex

variable (L : FilteredF2LoopComplex)

/-- A chain `z : L.C k` is a cycle (`dz = 0` for `k ≥ 1`, automatic for `k = 0`). -/
def IsCycle : ∀ {k : ℕ}, L.C k → Prop
  | 0, _ => True
  | k + 1, z => L.d k z = 0

/-- A chain `z : L.C k` is globally null-homologous (`z = d w` for some `w : L.C (k+1)`). -/
def IsBoundary {k : ℕ} (z : L.C k) : Prop :=
  ∃ w : L.C (k + 1), L.d k w = z

lemma boundary_isCycle : ∀ {k : ℕ} {z : L.C k}, L.IsBoundary z → L.IsCycle z
  | 0, _, _ => trivial
  | k + 1, z, ⟨w, hw⟩ => by rw [← hw]; exact L.dd k w

/-- Homology class predicate on `L.C k`: `z₁` and `z₂` are cycles with `z₁ - z₂` a boundary. -/
def Homologous {k : ℕ} (z₁ z₂ : L.C k) : Prop :=
  L.IsCycle z₁ ∧ L.IsCycle z₂ ∧ L.IsBoundary (z₁ + z₂)

/-- A cycle `z` is representable in open sublevel `< a` if it is homologous to a cycle
supported in `< a`. -/
def RepInSublevel {k : ℕ} (z : L.C k) (a : ℝ) : Prop :=
  ∃ z' : L.C k, L.IsCycle z' ∧ L.suppLt z' a ∧ L.Homologous z z'

/-- Critical length `c(ξ) = inf { a : ℝ | 0 < a ∧ RepInSublevel z a }`. -/
noncomputable def critLevel {k : ℕ} (z : L.C k) : ℝ :=
  sInf { a : ℝ | 0 < a ∧ L.RepInSublevel z a }

/-- Fixed-degree quantitative filling bound `C_b`: every globally null-homologous
`b`-cycle supported in `< a` (`a > 0`) admits a filling chain supported in `< a + C_b`. -/
def HasDegreeFillingBound (b : ℕ) (Cb : ℝ) : Prop :=
  0 < Cb ∧
  ∀ {a : ℝ} {z : L.C b}, 0 < a → L.IsBoundary z → L.suppLt z a →
    ∃ w : L.C (b + 1), L.d b w = z ∧ L.suppLt w (a + Cb)

/-- Uniform (degree-independent) quantitative filling bound `D` across all degrees `j`. -/
def HasUniformFilling (D : ℝ) : Prop :=
  0 < D ∧ ∀ (j : ℕ), L.HasDegreeFillingBound j D

/-- Abstracted finite-diagram cut package on `(L, x, z')` corresponding to
CDZ v2 Proposition 2.8 for a cocycle representative of `θ^{⊛ r}` with vanishing
threshold `l > 0` and fixed short-arc constant `κ > 0`. -/
structure CutSquarePackage (r p Q : ℕ) (l κ : ℝ) where
  cutL : ∀ {j : ℕ}, L.C (j + Q) → L.C j
  cutR : ∀ {j : ℕ}, L.C (j + Q) → L.C j
  square : ∀ {i j : ℕ}, L.C i → L.C j → L.C (i + j + 1 - Q)
  cutL_cycle : ∀ {j : ℕ} {z : L.C (j + Q)}, L.IsBoundary z → L.IsBoundary (cutL z)
  cutL_supp : ∀ {j : ℕ} {z : L.C (j + Q)} {a : ℝ},
    L.suppLt z a → L.suppLt (cutL z) (a - l + κ)
  cutR_isCycle : ∀ {j : ℕ} {z : L.C (j + Q)}, L.IsCycle z → L.IsCycle (cutR z)
  cutR_supp : ∀ {j : ℕ} {z : L.C (j + Q)} {a : ℝ},
    L.suppLt z a → L.suppLt (cutR z) (a - l + κ)
  square_boundary_above_p : ∀ {i j : ℕ} (x : L.C (i + Q)) (y : L.C (j + Q))
    (_hx : L.IsCycle x) (_hy : L.IsCycle y)
    (hi : p < i + Q) (hj : p < j + Q),
    L.d (i + j + Q) (cast (congrArg L.C (by omega)) (square x y)) =
      cast (congrArg L.C (by omega)) (L.mul (cutR y) x) +
      cast (congrArg L.C (by omega)) (L.mul y (cutL x))
  square_supp : ∀ {i j : ℕ} {x : L.C i} {y : L.C j} {a a' : ℝ},
    L.suppLt x a → L.suppLt y a' → L.suppLt (square x y) (a + a' - l + κ)

end FilteredF2LoopComplex

/-! ## 4. Equivariant Borel Cohomology Package & CDZ Theorem 6.1 Hypotheses -/

/-- Graded `𝔽₂`-cohomology algebra data on `Λ_Y` relative to constant loops `Y`,
capturing `B(Y) = ⊕ H_R^j`, `L(Y) = ⊕ H_G^j`, `res`, `w`, `U`, and `h = ev_0^* η`. -/
structure RelativeBorelPackage where
  B : ℕ → Type
  B_add : ∀ j, AddCommGroup (B j)
  B_mod : ∀ j, Module (ZMod 2) (B j)
  L : ℕ → Type
  L_add : ∀ j, AddCommGroup (L j)
  L_mod : ∀ j, Module (ZMod 2) (L j)
  res : ∀ {j}, L j →ₗ[ZMod 2] B j
  mulW : ∀ {j}, B j →ₗ[ZMod 2] B (j + 1)
  mulU : ∀ {j}, L j →ₗ[ZMod 2] L (j + 2)
  evalDeg : ℕ
  cupH : ∀ {j}, B j →ₗ[ZMod 2] B (j + evalDeg)

attribute [instance] RelativeBorelPackage.B_add RelativeBorelPackage.B_mod
  RelativeBorelPackage.L_add RelativeBorelPackage.L_mod

namespace RelativeBorelPackage

variable (P : RelativeBorelPackage)

/-- Iterate `mulW` `k` times. -/
def powW : (k : ℕ) → ∀ {j}, P.B j → P.B (j + k)
  | 0, _, x => x
  | k + 1, j, x => cast (congrArg P.B (by omega)) (P.mulW (powW k x))

/-- Iterate `mulU` `k` times. -/
def powU : (k : ℕ) → ∀ {j}, P.L j → P.L (j + 2 * k)
  | 0, _, x => x
  | k + 1, j, x => cast (congrArg P.L (by omega)) (P.mulU (powU k x))

/-- CDZ Theorem 6.1 equivariant hypotheses (3)–(5) on `P` for model `M`:
- (3) `B(Y) = W ⊕ hW ⊕ W₀` with `w^{N_w} B(Y) = 0`;
- (4) homogeneous elements of `W` have `G`-lifts annihilated by `U^{N_U}`, and
      homogeneous elements of `W₀` have `G`-lifts;
- (5) nonzero classes `X_{2j+1} ∈ W^{λ_{2j+1}}` with consecutive gap `M.oddGap`. -/
structure EquivariantConditions (M : CrossModel) where
  evalDeg_eq : P.evalDeg = M.evalDeg
  inW : ∀ {j}, P.B j → Prop
  inW0 : ∀ {j}, P.B j → Prop
  inW_add : ∀ {j} {x y : P.B j}, inW x → inW y → inW (x + y)
  inW0_add : ∀ {j} {x y : P.B j}, inW0 x → inW0 y → inW0 (x + y)
  decomp : ∀ {j} (x : P.B j),
    (∃ w1 : P.B j, inW w1 ∧ ∃ w0 : P.B j, inW0 w0 ∧
      (∀ (h_ge : P.evalDeg ≤ j), ∃ w2 : P.B (j - P.evalDeg), inW w2 ∧
        x = w1 + cast (congrArg P.B (by omega)) (P.cupH w2) + w0) ∧
      (j < P.evalDeg → x = w1 + w0))
  w_annihilates : ∀ {j} (x : P.B j), P.powW M.Nw x = 0
  W_lift_torsion : ∀ {j} (x : P.B j), inW x →
    ∃ z : P.L j, P.res z = x ∧ P.powU M.Nu z = 0
  W0_lift : ∀ {j} (x : P.B j), inW0 x → ∃ z : P.L j, P.res z = x
  oddClasses : ∀ (k : ℕ), P.B (M.oddClassDeg k)
  oddClasses_inW : ∀ (k : ℕ), inW (oddClasses k)
  oddClasses_ne_zero : ∀ (k : ℕ), oddClasses k ≠ 0

end RelativeBorelPackage

/-- Filtered free-loop relative homology `(X_a, M)` satisfying CDZ Theorem 6.1
Conditions (1) and (2) for `X_a = { F < a }`. -/
structure FreeLoopEnergyConditions where
  chi : ℝ
  chi_pos : 0 < chi
  D : ℝ
  D_pos : 0 < D
  Csp : ℝ
  Csp_nonneg : 0 ≤ Csp
  H_rel : ℝ → ℕ → Type
  H_total : ℕ → Type
  H_total_add : ∀ j, AddCommGroup (H_total j)
  H_total_mod : ∀ j, Module (ZMod 2) (H_total j)
  H_total_finDim : ∀ j, Module.Finite (ZMod 2) (H_total j)
  H_rel_add : ∀ a j, AddCommGroup (H_rel a j)
  H_rel_mod : ∀ a j, Module (ZMod 2) (H_rel a j)
  inc : ∀ {a b j}, a ≤ b → H_rel a j →ₗ[ZMod 2] H_rel b j
  toTotal : ∀ a j, H_rel a j →ₗ[ZMod 2] H_total j
  cond1_uniform_filling : ∀ (a : ℝ) (j : ℕ) (x : H_rel a j),
    toTotal a j x = 0 → inc (show a ≤ a + D by linarith) x = 0
  cond2_below_zero : ∀ (a : ℝ) (j : ℕ), a < chi * j - Csp →
    ∀ x : H_rel a j, toTotal a j x = 0
  cond2_above_surj : ∀ (a : ℝ) (j : ℕ), chi * j + Csp < a →
    Function.Surjective (toTotal a j)

attribute [instance] FreeLoopEnergyConditions.H_total_add FreeLoopEnergyConditions.H_total_mod
  FreeLoopEnergyConditions.H_total_finDim FreeLoopEnergyConditions.H_rel_add FreeLoopEnergyConditions.H_rel_mod

/-- Combined five hypotheses (1)–(5) of CDZ v2 Theorem 6.1 on `(M, g)` for model `K`. -/
structure CdzTheorem61Hypotheses (K : CrossModel) where
  energyConds : FreeLoopEnergyConditions
  borel : RelativeBorelPackage
  equivConds : borel.EquivariantConditions K

end HomotopyCrossGeodesics
