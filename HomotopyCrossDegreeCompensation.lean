import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HomotopyCrossCarriers
import HomotopyCrossCriticalBands

/-!
# Degree-Independent Length Compensation, Unit Recovery, and GH Naturality

This module contains the **Kernel-Only** proofs of the paper's core new
target-metric arguments (plus the coefficient-lifting and cap-product
identities used to transport the model algebra):

1. `ghProduct_pullback_mod2_of_integral_lift`: Torsion-free / `ℤ_{(2)}`-local
   UCT reduction showing that integral avoiding-stick / GH coproduct naturality
   and mod-2 surjectivity of integral homology imply
   `(Ω f)^*(α ⊛ β) = (Ω f)^* α ⊛ (Ω f)^* β`.
2. `sphere_diagonal_odd_coeff_mod2` and `projective_twice_e_lt_nu` /
   `no_positive_split_of_nu`: The mod-2 diagonal primitivity checks
   `(2k + 1 : ZMod 2) = 1` (spheres) and `ν - 2e > 0` (`ℂP^m`, `ℍP^m`, `𝕆P^2`),
   yielding `β ∩ (u y^k) = y^k`.
3. `rightCut_unit_recovery`: Target-metric Lemma 2.16 — recovering the
   degree-`0` unit class `[D_T^R(Y_r)] = [1]` from the same-diagram cut square
   `(Y_{r+1}, Y_r)` over `𝔽₂`.
4. `uniformFilling_of_fixedDegreeBounds`: Target-metric Proposition 2.18 —
   combining fixed-degree filling bounds ONLY for `0 ≤ b < ν` with the gap
   `c_r - t_r ≤ c_1` and the `𝔽₂` chain cancellation
   `∂(Y_r * w + H_T(z, Y_r) + v' * z + unitPrism z) = z`
   to produce a single degree-independent filling increment `D_ℓ` valid for
   **all** degrees `j : ℕ` and all positive length levels `a > 0`.
-/

namespace HomotopyCrossGeodesics

/-! ## 1. Mod-2 GH Naturality from Integral Lifting & Primitivity Checks -/

/-- Abstract Kronecker-paired GH product naturality via integral lifting (`UCT`):
if every mod-2 homology class `z` in `HM` lifts to an integral class `z_int`
whose image in `HP` commutes with the integral coproduct, and reduction mod 2
intertwines the coproduct and Kronecker pairing, then `(Ω f)^*` preserves `⊛`. -/
theorem ghProduct_pullback_mod2_of_integral_lift
    {HM HP OutM OutP CohM CohP OutCohM OutCohP : Type*}
    (f_star : HM → HP)
    (f_out_star : OutM → OutP)
    (f_pull : CohP → CohM)
    (f_out_pull : OutCohP → OutCohM)
    (HM_int HP_int OutM_int OutP_int : Type*)
    (f_star_int : HM_int → HP_int)
    (f_out_star_int : OutM_int → OutP_int)
    (redH_M : HM_int → HM)
    (redH_P : HP_int → HP)
    (redOut_M : OutM_int → OutM)
    (redOut_P : OutP_int → OutP)
    (coprod_int_M : HM_int → OutM_int)
    (coprod_int_P : HP_int → OutP_int)
    (coprod_M : HM → OutM)
    (coprod_P : HP → OutP)
    (pairM : OutCohM → OutM → ZMod 2)
    (pairP : OutCohP → OutP → ZMod 2)
    (pairHM : CohM → HM → ZMod 2)
    (pairHP : CohP → HP → ZMod 2)
    (extProdM : CohM → CohM → OutCohM)
    (extProdP : CohP → CohP → OutCohP)
    (ghM : CohM → CohM → CohM)
    (ghP : CohP → CohP → CohP)
    (h_red_surj : Function.Surjective redH_M)
    (h_red_comm_H : ∀ x : HM_int, redH_P (f_star_int x) = f_star (redH_M x))
    (h_red_comm_Out : ∀ y : OutM_int, redOut_P (f_out_star_int y) = f_out_star (redOut_M y))
    (h_coprod_red_M : ∀ x : HM_int, coprod_M (redH_M x) = redOut_M (coprod_int_M x))
    (h_coprod_red_P : ∀ x : HP_int, coprod_P (redH_P x) = redOut_P (coprod_int_P x))
    (h_clivio_int : ∀ x : HM_int, f_out_star_int (coprod_int_M x) = coprod_int_P (f_star_int x))
    (h_ext_nat : ∀ a b : CohP, f_out_pull (extProdP a b) = extProdM (f_pull a) (f_pull b))
    (h_pair_nat_H : ∀ (c : CohP) (z : HM), pairHM (f_pull c) z = pairHP c (f_star z))
    (h_pair_nat_Out : ∀ (c : OutCohP) (w : OutM),
      pairM (f_out_pull c) w = pairP c (f_out_star w))
    (h_gh_def_M : ∀ (a b : CohM) (z : HM), pairHM (ghM a b) z = pairM (extProdM a b) (coprod_M z))
    (h_gh_def_P : ∀ (a b : CohP) (z : HP), pairHP (ghP a b) z = pairP (extProdP a b) (coprod_P z))
    (h_pair_ext : ∀ (c₁ c₂ : CohM), (∀ z : HM, pairHM c₁ z = pairHM c₂ z) → c₁ = c₂)
    (a b : CohP) :
    f_pull (ghP a b) = ghM (f_pull a) (f_pull b) := by
  apply h_pair_ext
  intro z
  obtain ⟨z_int, rfl⟩ := h_red_surj z
  rw [h_pair_nat_H, h_gh_def_P, h_gh_def_M, ← h_ext_nat, h_pair_nat_Out]
  have hcop : f_out_star (coprod_M (redH_M z_int)) = coprod_P (f_star (redH_M z_int)) := by
    rw [h_coprod_red_M, ← h_red_comm_Out, h_clivio_int, ← h_coprod_red_P, h_red_comm_H]
  rw [hcop]

/-- Sphere diagonal primitivity check: `(2 * k + 1 : ZMod 2) = 1`, ensuring the
coefficient of `v ⊗ v^{2k}` in `Δ(v^{2k+1})` is nonzero in `𝔽₂`. -/
theorem sphere_diagonal_odd_coeff_mod2 (k : ℕ) :
    ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- Projective degree-gap check: for every projective/Cayley model (`ℂP^m`, `ℍP^m`
with `m ≥ 2`, or `𝕆P^2`), `2 * e < ν`, so no pair of positive degrees in
`{ k * ν, k * ν + e }` can sum to `ν`, forcing both `u` and `y` to be
diagonal-primitive. -/
theorem projective_twice_e_lt_nu : ∀ M : CrossModel,
    (∀ n hn, M ≠ CrossModel.sphere n hn) → 2 * M.e < M.nu
  | CrossModel.sphere n hn, hne => False.elim (hne n hn rfl)
  | CrossModel.complexProj m hm, _ => by dsimp [CrossModel.e, CrossModel.nu]; omega
  | CrossModel.quaternionicProj m hm, _ => by dsimp [CrossModel.e, CrossModel.nu]; omega
  | CrossModel.cayleyPlane, _ => by dsimp [CrossModel.e, CrossModel.nu]; decide

/-- Arithmetic exclusion of nontrivial diagonal splits of `ν` for projective/Cayley
models: if `a, b > 0` both lie in `{ k * ν | k ≥ 0 } ∪ { k * ν + e | k ≥ 0 }`
and `a + b = ν`, a contradiction follows from `2 * e < ν`. -/
theorem no_positive_split_of_nu {e ν a b : ℕ} (he : 0 < e) (h2e : 2 * e < ν)
    (ha_pos : 0 < a) (hb_pos : 0 < b)
    (ha : (∃ k, a = k * ν) ∨ (∃ k, a = k * ν + e))
    (hb : (∃ k, b = k * ν) ∨ (∃ k, b = k * ν + e))
    (hsum : a + b = ν) : False := by
  rcases ha with ⟨ka, rfl⟩ | ⟨ka, rfl⟩ <;> rcases hb with ⟨kb, rfl⟩ | ⟨kb, rfl⟩
  · have hka : 1 ≤ ka := Nat.pos_of_ne_zero (fun h => by simp [h] at ha_pos)
    have hkb : 1 ≤ kb := Nat.pos_of_ne_zero (fun h => by simp [h] at hb_pos)
    nlinarith
  · have hka : 1 ≤ ka := Nat.pos_of_ne_zero (fun h => by simp [h] at ha_pos)
    nlinarith
  · have hkb : 1 ≤ kb := Nat.pos_of_ne_zero (fun h => by simp [h] at hb_pos)
    nlinarith
  · rcases ka with _ | ka <;> rcases kb with _ | kb
    · simp only [zero_mul, zero_add] at hsum; omega
    · have h1 : 1 * ν ≤ (kb + 1) * ν := Nat.mul_le_mul_right ν (Nat.succ_pos kb)
      omega
    · have h1 : 1 * ν ≤ (ka + 1) * ν := Nat.mul_le_mul_right ν (Nat.succ_pos ka)
      omega
    · have h1 : 1 * ν ≤ (ka + 1) * ν := Nat.mul_le_mul_right ν (Nat.succ_pos ka)
      omega

/-! ## 2. Transport Helpers for `FilteredF2LoopComplex` -/

namespace FilteredF2LoopComplex

section Helpers

variable (L : FilteredF2LoopComplex)

private lemma zmod2_add_self {k : ℕ} (x : L.C k) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, zero_smul]
  simpa [add_smul, one_smul] using h

private lemma cast_add {a b : ℕ} (h : a = b) (x y : L.C a) :
    cast (congrArg L.C h) (x + y) =
      cast (congrArg L.C h) x + cast (congrArg L.C h) y := by
  subst h; rfl

private lemma cast_zero {a b : ℕ} (h : a = b) :
    cast (congrArg L.C h) (0 : L.C a) = 0 := by
  subst h; rfl

private lemma cast_cast_eq {α β γ : Type _} (h1 : α = β) (h2 : β = γ) (x : α) :
    cast h2 (cast h1 x) = cast (h1.trans h2) x := by
  cases h1; cases h2; rfl

private lemma cast_self_eq {α : Type _} (h : α = α) (x : α) :
    cast h x = x := rfl

private lemma cast_d {a b : ℕ} (h : a = b) (w : L.C (a + 1)) :
    L.d b (cast (congrArg L.C (by rw [h])) w) =
      cast (congrArg L.C h) (L.d a w) := by
  subst h; rfl

private lemma isCycle_cast {a b : ℕ} (h : a = b) {x : L.C a} :
    L.IsCycle (cast (congrArg L.C h) x) ↔ L.IsCycle x := by
  subst h; rfl

private lemma isBoundary_cast {a b : ℕ} (h : a = b) {x : L.C a} :
    L.IsBoundary (cast (congrArg L.C h) x) ↔ L.IsBoundary x := by
  subst h; rfl

private lemma suppLt_cast {a b : ℕ} (h : a = b) {x : L.C a} {r : ℝ} :
    L.suppLt (cast (congrArg L.C h) x) r ↔ L.suppLt x r := by
  subst h; rfl

private lemma isBoundary_add {k : ℕ} {x y : L.C k}
    (hx : L.IsBoundary x) (hy : L.IsBoundary y) : L.IsBoundary (x + y) := by
  rcases hx with ⟨wx, rfl⟩
  rcases hy with ⟨wy, rfl⟩
  exact ⟨wx + wy, map_add (L.d k) wx wy⟩

private lemma isBoundary_left_of_sum_zero {k : ℕ} {x y : L.C k}
    (hsum : L.IsBoundary (x + y)) (hx : L.IsBoundary x) :
    L.IsBoundary y := by
  have h := L.isBoundary_add hx hsum
  have heq : x + (x + y) = y := by
    rw [← add_assoc, L.zmod2_add_self x, zero_add]
  rwa [heq] at h

private lemma cast_mul_left {a b j : ℕ} (h : a = b) (x : L.C a) (y : L.C j) :
    L.mul (cast (congrArg L.C h) x) y =
      cast (congrArg L.C (by rw [h])) (L.mul x y) := by
  subst h; rfl

private lemma cast_mul_right {i a b : ℕ} (h : a = b) (x : L.C i) (y : L.C a) :
    L.mul x (cast (congrArg L.C h) y) =
      cast (congrArg L.C (by rw [h])) (L.mul x y) := by
  subst h; rfl

private lemma cast_d_cast {a b c : ℕ} (h1 : c = b + 1) (h2 : c = a + 1) (h3 : b = a)
    (w : L.C c) :
    L.d b (cast (congrArg L.C h1) w) =
      cast (congrArg L.C h3.symm) (L.d a (cast (congrArg L.C h2) w)) := by
  subst h3; subst h1; rfl

private lemma mul_isBoundary_left :
    ∀ {i j : ℕ} {x : L.C i} {y : L.C j},
      L.IsBoundary x → L.IsCycle y → L.IsBoundary (L.mul x y)
  | i, 0, x, y, ⟨wx, hwx⟩, _ => by
      refine ⟨cast (congrArg L.C (by omega : (i + 1) + 0 = i + 0 + 1)) (L.mul wx y), ?_⟩
      have hm := L.mul_leibniz_zero_right wx y
      rw [hwx] at hm
      simpa using hm
  | i, j + 1, x, y, ⟨wx, hwx⟩, hy => by
      have hy0 : L.d j y = 0 := hy
      refine ⟨cast (congrArg L.C (by omega : (i + 1) + (j + 1) = (i + (j + 1)) + 1)) (L.mul wx y), ?_⟩
      have hm := L.mul_leibniz wx y
      rw [hwx, hy0, L.mul_zero_right wx, L.cast_zero (by omega : (i + 1) + j = i + j + 1), add_zero] at hm
      rw [L.cast_d_cast (by omega : (i + 1) + (j + 1) = (i + (j + 1)) + 1)
          (by omega : (i + 1) + (j + 1) = (i + j + 1) + 1)
          (by omega : i + (j + 1) = i + j + 1) (L.mul wx y),
        hm]
      simp only [cast_self_eq]

/-- **Target-Metric Lemma 2.16 (CDZ v2)**:
Suppose `(Y_{r+1}, Y_r)` is placed in a finite cut-square diagram `pkg` for
`θ^{⊛ r}` (`Q = r * ν`, `p < r * ν`). Assume:
1. `[D_T^R(Y_r)] = s • [1]` in `H_0(Ω_M; 𝔽₂)` for some `s : ZMod 2` (by
   path-connectedness of `Ω_M`);
2. `[Y_r * D_T^L(Y_{r+1})] = [Y_{r+1}]` in `H_{(r+1)ν}` (from `⟨ϑ₁, D_T^L Y_{r+1}⟩ = 1`);
3. `Y_{r+1}` is not a boundary (`[Y_{r+1}] ≠ 0` in `H_{(r+1)ν}`).
Then `s = 1`, so `D_T^R(Y_r) + 1` is a degree-`0` boundary! -/
theorem rightCut_unit_recovery
    {r ν p : ℕ} {l κ : ℝ} (hν : 0 < ν) (_hr : 1 ≤ r) (hp : p < r * ν)
    (pkg : L.CutSquarePackage r p (r * ν) l κ)
    (Yr : L.C (r * ν)) (hYr_cyc : L.IsCycle Yr)
    (Ynext : L.C ((r + 1) * ν)) (hYnext_cyc : L.IsCycle Ynext)
    (hYnext_nonbd : ¬ L.IsBoundary Ynext)
    (s : ZMod 2)
    (hRight : L.Homologous
      (pkg.cutR (cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) Yr))
      (s • L.one))
    (hLeftProd : L.Homologous
      (cast (congrArg L.C (by ring : r * ν + ν = (r + 1) * ν))
        (L.mul Yr (pkg.cutL (cast (congrArg L.C (by ring : (r + 1) * ν = ν + r * ν)) Ynext))))
      Ynext) :
    L.IsBoundary
      (pkg.cutR (cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) Yr) + L.one) := by
  have hs_cases : s = 0 ∨ s = 1 := by
    fin_cases s
    · left; rfl
    · right; rfl
  rcases hs_cases with rfl | rfl
  · exfalso
    have hr_bd : L.IsBoundary
        (pkg.cutR (cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) Yr)) := by
      have h := hRight.2.2
      simpa only [zero_smul, add_zero] using h
    let x : L.C (ν + r * ν) := cast (congrArg L.C (by ring : (r + 1) * ν = ν + r * ν)) Ynext
    let y : L.C (0 + r * ν) := cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) Yr
    have hx_cyc : L.IsCycle x := (L.isCycle_cast (by ring : (r + 1) * ν = ν + r * ν)).mpr hYnext_cyc
    have hy_cyc : L.IsCycle y := (L.isCycle_cast (by omega : r * ν = 0 + r * ν)).mpr hYr_cyc
    have hsq := pkg.square_boundary_above_p x y hx_cyc hy_cyc (by omega) (by omega)
    have hsq_bd : L.IsBoundary
        (cast (congrArg L.C (by omega : 0 + (ν + r * ν) = ν + 0 + r * ν)) (L.mul (pkg.cutR y) x) +
         cast (congrArg L.C (by omega : (0 + r * ν) + ν = ν + 0 + r * ν)) (L.mul y (pkg.cutL x))) :=
      ⟨cast (congrArg L.C (by omega : (ν + r * ν) + (0 + r * ν) + 1 - r * ν = ν + 0 + r * ν + 1)) (pkg.square x y),
        hsq⟩
    have h1_bd : L.IsBoundary
        (cast (congrArg L.C (by omega : 0 + (ν + r * ν) = ν + 0 + r * ν)) (L.mul (pkg.cutR y) x)) :=
      (L.isBoundary_cast (by omega : 0 + (ν + r * ν) = ν + 0 + r * ν)).mpr
        (L.mul_isBoundary_left hr_bd hx_cyc)
    have h2_bd : L.IsBoundary
        (cast (congrArg L.C (by omega : (0 + r * ν) + ν = ν + 0 + r * ν)) (L.mul y (pkg.cutL x))) :=
      L.isBoundary_left_of_sum_zero hsq_bd h1_bd
    have h2_bd' : L.IsBoundary
        (cast (congrArg L.C (by ring : r * ν + ν = (r + 1) * ν))
          (L.mul Yr (pkg.cutL x))) := by
      have hy_eq := L.cast_mul_left (by omega : r * ν = 0 + r * ν) Yr (pkg.cutL x)
      change L.mul y (pkg.cutL x) = _ at hy_eq
      rw [hy_eq] at h2_bd
      simp only [cast_cast_eq] at h2_bd
      exact (L.isBoundary_cast (by ring : r * ν + ν = (r + 1) * ν)).mpr
        ((L.isBoundary_cast (by omega : r * ν + ν = ν + 0 + r * ν)).mp h2_bd)
    have hY_bd : L.IsBoundary Ynext := by
      have h := L.isBoundary_add h2_bd' hLeftProd.2.2
      have heq : cast (congrArg L.C (by ring : r * ν + ν = (r + 1) * ν)) (L.mul Yr (pkg.cutL x)) +
          (cast (congrArg L.C (by ring : r * ν + ν = (r + 1) * ν)) (L.mul Yr (pkg.cutL x)) + Ynext) = Ynext := by
        rw [← add_assoc, L.zmod2_add_self, zero_add]
      rwa [heq] at h
    exact hYnext_nonbd hY_bd
  · have h := hRight.2.2
    simpa only [one_smul] using h

/-! ## 4. Target-Metric Proposition 2.18: Degree-Independent Filling Bound -/

private lemma mul_zero_left (L : FilteredF2LoopComplex) {i j : ℕ} (y : L.C j) :
    L.mul (0 : L.C i) y = 0 := by
  have h := L.mul_add_left (0 : L.C i) (0 : L.C i) y
  rw [zero_add] at h
  have hsub := congrArg (· + L.mul (0 : L.C i) y) h
  rw [add_assoc, L.zmod2_add_self, add_zero] at hsub
  exact hsub.symm

private lemma d_mul_cycle_left (L : FilteredF2LoopComplex)
    {i j : ℕ} (Yr : L.C i) (hYr : L.IsCycle Yr) (w : L.C (j + 1)) (hi : 1 ≤ i) :
    L.d (i + j) (cast (congrArg L.C (by omega : i + (j + 1) = (i + j) + 1)) (L.mul Yr w)) =
      L.mul Yr (L.d j w) := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hYr0 : L.d i' Yr = 0 := hYr
  have hm := L.mul_leibniz Yr w
  rw [hYr0, L.mul_zero_left w, L.cast_zero (by omega : i' + (j + 1) = i' + j + 1), zero_add] at hm
  rw [L.cast_d_cast (by omega : (i' + 1) + (j + 1) = (i' + 1 + j) + 1)
      (by omega : (i' + 1) + (j + 1) = (i' + j + 1) + 1)
      (by omega : i' + 1 + j = i' + j + 1) (L.mul Yr w),
    hm]
  simp only [cast_cast_eq, cast_self_eq]

private lemma d_mul_cycle_right (L : FilteredF2LoopComplex)
    {j : ℕ} (v' : L.C 1) (z : L.C j) (hz : L.IsCycle z) :
    L.d j (cast (congrArg L.C (by omega : 1 + j = j + 1)) (L.mul v' z)) =
      cast (congrArg L.C (by omega : 0 + j = j)) (L.mul (L.d 0 v') z) := by
  cases j with
  | zero =>
      exact L.mul_leibniz_zero_right v' z
  | succ j' =>
      have hz0 : L.d j' z = 0 := hz
      have hm := L.mul_leibniz v' z
      rw [hz0, L.mul_zero_right v', L.cast_zero (by omega : (0 + 1) + j' = 0 + j' + 1), add_zero] at hm
      rw [L.cast_d_cast (by omega : 1 + (j' + 1) = (j' + 1) + 1)
          (by omega : (0 + 1) + (j' + 1) = (0 + j' + 1) + 1)
          (by omega : j' + 1 = 0 + j' + 1) (L.mul v' z),
        hm]
      simp only [cast_cast_eq]

/-- **Target-Metric Proposition 2.18 (CDZ v2)**:
Given fixed-degree filling bounds `C b` **only** for `0 ≤ b < ν`, cut packages
`pkg r` on `g` for `r ≥ 1` with vanishing threshold `l r = t r - ε > 0`,
representatives `Y r` with `suppLt (Y r) (c r + ε)`, length-compensation gap
`c r - t r ≤ c 1`, and degree-0 unit fillings `v' r` (from Lemma 2.16 + `C 0`),
define the **single degree-independent filling constant**
`D_ℓ := max 0 (c 1) + κ + sup_{0 ≤ b < ν} C_b + 1`.
Then `L.HasUniformFilling D_ℓ` holds across **every** degree `j : ℕ` and
every `a > 0`. -/
theorem uniformFilling_of_fixedDegreeBounds
    {ν dim : ℕ} (hν : 0 < ν) (hdim : 2 ≤ dim)
    (C : ℕ → ℝ) (hC : ∀ b < ν, L.HasDegreeFillingBound b (C b))
    (c t : ℕ → ℝ) (κ ε : ℝ) (hκ : 0 ≤ κ) (hε_pos : 0 < ε) (hε_bound : 4 * ε < 1)
    (hGap : ∀ r : ℕ, 0 < r → c r - t r ≤ c 1)
    (Yr : ∀ (r : ℕ), 1 ≤ r → L.C (r * ν))
    (hYr_cyc : ∀ (r : ℕ) (hr : 1 ≤ r), L.IsCycle (Yr r hr))
    (hYr_supp : ∀ (r : ℕ) (hr : 1 ≤ r), L.suppLt (Yr r hr) (c r + ε))
    (pkg : ∀ (r : ℕ) (hr : 1 ≤ r),
      L.CutSquarePackage r (r * ν - (dim - 1)) (r * ν) (t r - ε) κ)
    (v' : ∀ (r : ℕ) (hr : 1 ≤ r), L.C 1)
    (hv'_bd : ∀ (r : ℕ) (hr : 1 ≤ r),
      L.d 0 (v' r hr) =
        (pkg r hr).cutR (cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) (Yr r hr)) +
        L.one)
    (hv'_supp : ∀ (r : ℕ) (hr : 1 ≤ r), L.suppLt (v' r hr) (c 1 + κ + C 0 + 2 * ε)) :
    let hne : (Finset.range ν).Nonempty := ⟨0, Finset.mem_range.mpr hν⟩
    let D_ell : ℝ := max 0 (c 1) + κ + (Finset.range ν).sup' hne C + 1
    L.HasUniformFilling D_ell := by
  intro hne D_ell
  have hC0_pos : 0 < C 0 := (hC 0 hν).1
  have hC0_le_sup : C 0 ≤ (Finset.range ν).sup' hne C :=
    Finset.le_sup' C (Finset.mem_range.mpr hν)
  have hD_pos : 0 < D_ell := by
    dsimp [D_ell]
    have : 0 ≤ max 0 (c 1) := le_max_left _ _
    linarith
  refine ⟨hD_pos, fun j => ⟨hD_pos, ?_⟩⟩
  intro a z ha_pos hz_bd hz_supp
  by_cases hj : j < ν
  · obtain ⟨w, hw_bd, hw_supp⟩ := (hC j hj).2 ha_pos hz_bd hz_supp
    have hCj_le : C j ≤ (Finset.range ν).sup' hne C :=
      Finset.le_sup' C (Finset.mem_range.mpr hj)
    have hle : a + C j ≤ a + D_ell := by
      dsimp [D_ell]
      have : 0 ≤ max 0 (c 1) := le_max_left _ _
      linarith
    exact ⟨w, hw_bd, L.suppLt_mono hle hw_supp⟩
  · let r : ℕ := j / ν
    let b : ℕ := j % ν
    have hr : 1 ≤ r := Nat.div_pos (not_lt.mp hj) hν
    have hb : b < ν := Nat.mod_lt j hν
    have hjb : j = r * ν + b := by
      have := Nat.div_add_mod j ν
      rw [mul_comm] at this
      exact this.symm
    have hp_lt_rν : r * ν - (dim - 1) < r * ν := by
      have : 1 ≤ r * ν := Nat.mul_pos hr hν
      omega
    have hp_lt_j : r * ν - (dim - 1) < j := by omega
    let P := pkg r hr
    let yr := Yr r hr
    let z_cut_arg : L.C (b + r * ν) := cast (congrArg L.C (by omega : j = b + r * ν)) z
    let zL : L.C b := P.cutL z_cut_arg
    have hzL_bd : L.IsBoundary zL := by
      apply P.cutL_cycle
      exact (L.isBoundary_cast (by omega : j = b + r * ν)).mpr hz_bd
    have hzL_supp : L.suppLt zL (a - (t r - ε) + κ) :=
      P.cutL_supp ((L.suppLt_cast (by omega : j = b + r * ν)).mpr hz_supp)
    let A : ℝ := a - (t r - ε) + κ
    have hCb_pos : 0 < C b := (hC b hb).1
    have hCb_le_sup : C b ≤ (Finset.range ν).sup' hne C :=
      Finset.le_sup' C (Finset.mem_range.mpr hb)
    have hc1_le : c 1 ≤ max 0 (c 1) := le_max_right _ _
    have hgap_r : c r - t r ≤ c 1 := hGap r hr
    have h2ε_lt : 2 * ε < 1 := by linarith
    have hw_ex : ∃ w : L.C (b + 1), L.d b w = zL ∧
        L.suppLt (cast (congrArg L.C (by omega : r * ν + (b + 1) = j + 1)) (L.mul yr w)) (a + D_ell) := by
      by_cases hA : A ≤ 0
      · have hzL_zero : zL = 0 := L.suppLt_nonpos_eq_zero hzL_supp hA
        refine ⟨0, ?_, ?_⟩
        · rw [map_zero, hzL_zero]
        · rw [L.mul_zero_right yr, L.cast_zero (by omega : r * ν + (b + 1) = j + 1)]
          exact L.suppLt_zero (j + 1) (by linarith)
      · have hA_pos : 0 < A := lt_of_not_ge hA
        obtain ⟨w, hw_bd, hw_supp⟩ := (hC b hb).2 hA_pos hzL_bd hzL_supp
        refine ⟨w, hw_bd, ?_⟩
        rw [L.suppLt_cast (by omega : r * ν + (b + 1) = j + 1)]
        have hmul_supp : L.suppLt (L.mul yr w) ((c r + ε) + (A + C b)) :=
          L.mul_suppLt (hYr_supp r hr) hw_supp
        have hbound : (c r + ε) + (A + C b) ≤ a + D_ell := by
          dsimp [A, D_ell]
          linarith
        exact L.suppLt_mono hbound hmul_supp
    obtain ⟨w, hw_bd, hw_mul_supp⟩ := hw_ex
    let yr_sq : L.C (0 + r * ν) := cast (congrArg L.C (by omega : r * ν = 0 + r * ν)) yr
    let term1 : L.C (j + 1) :=
      cast (congrArg L.C (by omega : r * ν + (b + 1) = j + 1)) (L.mul yr w)
    let term2 : L.C (j + 1) :=
      cast (congrArg L.C (by omega : (b + r * ν) + (0 + r * ν) + 1 - r * ν = j + 1))
        (P.square z_cut_arg yr_sq)
    let term3 : L.C (j + 1) :=
      cast (congrArg L.C (by omega : 1 + j = j + 1)) (L.mul (v' r hr) z)
    let term4 : L.C (j + 1) := L.unitPrism z
    let W : L.C (j + 1) := term1 + term2 + term3 + term4
    refine ⟨W, ?_, ?_⟩
    · have hz_cyc : L.IsCycle z := L.boundary_isCycle hz_bd
      have hz_cut_cyc : L.IsCycle z_cut_arg := (L.isCycle_cast (by omega : j = b + r * ν)).mpr hz_cyc
      have hyr_sq_cyc : L.IsCycle yr_sq := (L.isCycle_cast (by omega : r * ν = 0 + r * ν)).mpr (hYr_cyc r hr)
      have h1 : L.d j term1 =
          cast (congrArg L.C (by omega : r * ν + b = j)) (L.mul yr zL) := by
        dsimp [term1]
        have hr_pos : 1 ≤ r * ν := Nat.mul_pos hr hν
        have hdm := L.d_mul_cycle_left yr (hYr_cyc r hr) w hr_pos
        rw [hw_bd] at hdm
        rw [L.cast_d_cast (by omega : r * ν + (b + 1) = j + 1)
            (by omega : r * ν + (b + 1) = (r * ν + b) + 1)
            (by omega : j = r * ν + b) (L.mul yr w),
          hdm]
      have h2 : L.d j term2 =
          cast (congrArg L.C (by omega : 0 + (b + r * ν) = j)) (L.mul (P.cutR yr_sq) z_cut_arg) +
          cast (congrArg L.C (by omega : (0 + r * ν) + b = j)) (L.mul yr_sq zL) := by
        dsimp [term2]
        have hsq := P.square_boundary_above_p z_cut_arg yr_sq hz_cut_cyc hyr_sq_cyc (by omega) (by omega)
        rw [L.cast_d_cast (by omega : (b + r * ν) + (0 + r * ν) + 1 - r * ν = j + 1)
            (by omega : (b + r * ν) + (0 + r * ν) + 1 - r * ν = (b + 0 + r * ν) + 1)
            (by omega : j = b + 0 + r * ν) (P.square z_cut_arg yr_sq),
          hsq, L.cast_add (by omega : b + 0 + r * ν = j)]
        simp only [cast_cast_eq]
        rfl
      have h3 : L.d j term3 =
          cast (congrArg L.C (by omega : 0 + j = j))
            (L.mul (P.cutR yr_sq + L.one) z) := by
        dsimp [term3]
        rw [L.d_mul_cycle_right (v' r hr) z hz_cyc, hv'_bd r hr]
      have h4 : L.d j term4 =
          cast (congrArg L.C (by omega : 0 + j = j)) (L.mul L.one z) + z := by
        dsimp [term4]
        apply L.unitPrism_boundary_cycle z
        intro k' hk
        subst hk
        exact hz_cyc
      have hpair_yr : cast (congrArg L.C (by omega : (0 + r * ν) + b = j)) (L.mul yr_sq zL) =
          cast (congrArg L.C (by omega : r * ν + b = j)) (L.mul yr zL) := by
        have h0 := L.cast_mul_left (by omega : r * ν = 0 + r * ν) yr zL
        change L.mul yr_sq zL = _ at h0
        rw [h0]
        simp only [cast_cast_eq]
      have hpair_cutR :
          cast (congrArg L.C (by omega : 0 + (b + r * ν) = j)) (L.mul (P.cutR yr_sq) z_cut_arg) =
          cast (congrArg L.C (by omega : 0 + j = j)) (L.mul (P.cutR yr_sq) z) := by
        have h0 := L.cast_mul_right (by omega : j = b + r * ν) (P.cutR yr_sq) z
        change L.mul (P.cutR yr_sq) z_cut_arg = _ at h0
        rw [h0]
        simp only [cast_cast_eq]
      rw [map_add, map_add, map_add, h1, h2, h3, h4, L.mul_add_left,
        L.cast_add (by omega : 0 + j = j), hpair_yr, hpair_cutR]
      set A1 := cast (congrArg L.C (by omega : r * ν + b = j)) (L.mul yr zL)
      set A2 := cast (congrArg L.C (by omega : 0 + j = j)) (L.mul (P.cutR yr_sq) z)
      set A3 := cast (congrArg L.C (by omega : 0 + j = j)) (L.mul L.one z)
      calc
        A1 + (A2 + A1) + (A2 + A3) + (A3 + z)
            = (A1 + A1) + (A2 + A2) + (A3 + A3) + z := by abel
        _ = 0 + 0 + 0 + z := by
            rw [L.zmod2_add_self A1, L.zmod2_add_self A2, L.zmod2_add_self A3]
        _ = z := by simp
    · apply L.suppLt_add (L.suppLt_add (L.suppLt_add hw_mul_supp _) _) _
      · dsimp [term2]
        rw [L.suppLt_cast (by omega : (b + r * ν) + (0 + r * ν) + 1 - r * ν = j + 1)]
        have hsq_supp : L.suppLt (P.square z_cut_arg yr_sq) (a + (c r + ε) - (t r - ε) + κ) :=
          P.square_supp ((L.suppLt_cast (by omega : j = b + r * ν)).mpr hz_supp)
            ((L.suppLt_cast (by omega : r * ν = 0 + r * ν)).mpr (hYr_supp r hr))
        have hbound : a + (c r + ε) - (t r - ε) + κ ≤ a + D_ell := by
          dsimp [D_ell]
          linarith
        exact L.suppLt_mono hbound hsq_supp
      · dsimp [term3]
        rw [L.suppLt_cast (by omega : 1 + j = j + 1)]
        have h3_supp : L.suppLt (L.mul (v' r hr) z) ((c 1 + κ + C 0 + 2 * ε) + a) :=
          L.mul_suppLt (hv'_supp r hr) hz_supp
        have hbound : (c 1 + κ + C 0 + 2 * ε) + a ≤ a + D_ell := by
          dsimp [D_ell]
          linarith
        exact L.suppLt_mono hbound h3_supp
      · dsimp [term4]
        exact L.suppLt_mono (by linarith) (L.unitPrism_suppLt hz_supp)

end Helpers

end FilteredF2LoopComplex

end HomotopyCrossGeodesics

#print axioms HomotopyCrossGeodesics.ghProduct_pullback_mod2_of_integral_lift
#print axioms HomotopyCrossGeodesics.sphere_diagonal_odd_coeff_mod2
#print axioms HomotopyCrossGeodesics.projective_twice_e_lt_nu
#print axioms HomotopyCrossGeodesics.no_positive_split_of_nu
#print axioms HomotopyCrossGeodesics.FilteredF2LoopComplex.rightCut_unit_recovery
#print axioms HomotopyCrossGeodesics.FilteredF2LoopComplex.uniformFilling_of_fixedDegreeBounds
