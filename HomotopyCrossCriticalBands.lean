import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import HomotopyCrossCarriers

/-!
# Critical Length Levels, Threshold Bands, and Two-Column Spectral Window

This module contains **Kernel-Only** proofs of:
1. `criticalLevelAndThresholdBands` (the scalar Fekete common-limit and
   two-sided band estimate from CDZ v2 Lemma 2.12 Step 4, matching the
   audited Atlas lemma).
2. The geometric sources of the scalar inequalities on the target metric:
   - Subadditivity of `c_r` under concatenation;
   - Rank-1 duality `t_r = c(u * y^{r-1})` and cap-product bracket
     `c_{r-1} ≤ t_r ≤ c_{r-1} + c_u`;
   - Degree-independent length compensation gap `c_r - t_r ≤ c_1`;
   - Quasi-superadditivity `t_{r+s} ≥ t_r + t_s - κ` from positive-degree
     GH cut pairing;
   - Positive slope `μ ≥ r_0 * ν / n > 0` and two-column based-loop spectral
     window `c(ξ) ∈ [χ j - C, χ j + C]`.
-/

open Filter Set Topology

namespace HomotopyCrossGeodesics

/-! ## 1. Scalar Fekete Common-Limit & Band Theorem (CDZ Lemma 2.12 Step 4) -/

private theorem limit_le_quotient {u : ℕ → ℝ} (hu : Subadditive u) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => u k / k) atTop (𝓝 L)) {r : ℕ} (hr : r ≠ 0) :
    L ≤ u r / r := by
  by_contra! h
  obtain ⟨x, hx, hxL⟩ := exists_between h
  obtain ⟨k, hk, hk'⟩ := ((hu.eventually_div_lt_of_div_lt hr hx).and
    (hL.eventually (lt_mem_nhds hxL))).exists
  exact (lt_asymm hk hk')

/-- The common limit and both pointwise bands (CDZ 2.13), from subadditivity of `c`,
the cap bracket (2.12), the gap `c_r - t_r ≤ c_1`, and threshold quasi-superadditivity
`t_r + t_s - κ ≤ t_{r+s}`. -/
theorem criticalLevelAndThresholdBands (c t : ℕ → ℝ) (cu κ : ℝ)
    (hc0 : c 0 = 0) (hcNonneg : ∀ r, 0 ≤ c r) (hc : Subadditive c)
    (hBracket : ∀ k, c k ≤ t (k + 1) ∧ t (k + 1) ≤ c k + cu)
    (hGap : ∀ r, 0 < r → c r - t r ≤ c 1)
    (hCut : ∀ r s, 0 < r → 0 < s → t r + t s - κ ≤ t (r + s)) :
    ∃ μ : ℝ, Tendsto (fun r : ℕ => c r / r) atTop (𝓝 μ) ∧
      Tendsto (fun r : ℕ => t r / r) atTop (𝓝 μ) ∧
      ∀ r : ℕ, 0 < r →
        (r * μ ≤ c r ∧ c r ≤ r * μ + c 1 + κ) ∧
        (r * μ - c 1 ≤ t r ∧ t r ≤ r * μ + κ) := by
  have hbdd : BddBelow (range fun r : ℕ => c r / r) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact div_nonneg (hcNonneg r) (Nat.cast_nonneg r)⟩
  let μ := hc.lim
  have hμ : Tendsto (fun r : ℕ => c r / r) atTop (𝓝 μ) := hc.tendsto_lim hbdd
  have hprev : Tendsto (fun k : ℕ => c k / ((k : ℝ) + 1)) atTop (𝓝 μ) := by
    have h := hμ.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at h
    apply h.congr
    intro k
    by_cases hk : k = 0
    · simp [hk, hc0]
    · field_simp [Nat.cast_ne_zero.mpr hk]
  have hcost : Tendsto (fun k : ℕ => cu / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat cu).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun r : ℕ => t r / r) atTop (𝓝 μ) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simp only [Nat.cast_add, Nat.cast_one]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hprev
      (show Tendsto (fun k : ℕ => (c k + cu) / ((k : ℝ) + 1)) atTop (𝓝 μ) by
        simpa [add_div] using hprev.add hcost)
    · exact fun k => div_le_div_of_nonneg_right (hBracket k).1 (by positivity)
    · exact fun k => div_le_div_of_nonneg_right (hBracket k).2 (by positivity)
  let u : ℕ → ℝ := fun r => if r = 0 then 0 else κ - t r
  have hu : Subadditive u := by
    intro r s
    by_cases hr : r = 0
    · simp [hr, u]
    by_cases hs : s = 0
    · simp [hs, u]
    have hrs : r + s ≠ 0 := by omega
    dsimp [u]
    rw [if_neg hr, if_neg hs, if_neg hrs]
    linarith [hCut r s (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hs)]
  have huLim : Tendsto (fun r : ℕ => u r / r) atTop (𝓝 (-μ)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat κ).sub ht
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with r hr
    dsimp [u]
    rw [if_neg hr, sub_div]
  refine ⟨μ, hμ, ht, ?_⟩
  intro r hr
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlow := (le_div_iff₀ hr').mp (hc.lim_le_div hbdd hr.ne')
  have hneg := (le_div_iff₀ hr').mp (limit_le_quotient hu huLim hr.ne')
  dsimp [u] at hneg
  rw [if_neg hr.ne'] at hneg
  dsimp [μ] at *
  constructor <;> constructor <;> linarith [hGap r hr, mul_comm (r : ℝ) hc.lim]

/-! ## 2. Derivation of Scalar Inequalities & Two-Column Spectral Window -/

/-- From subadditivity `c_{r+s} ≤ c_r + c_s` and the bracket `c_{r-1} ≤ t_r ≤ c_{r-1} + c_u`
we immediately deduce `c_r - t_r ≤ c_1` for every `r ≥ 1`. -/
theorem critLevel_sub_threshold_le_c1 (c t : ℕ → ℝ) (cu : ℝ)
    (hc : Subadditive c)
    (hBracket : ∀ k, c k ≤ t (k + 1) ∧ t (k + 1) ≤ c k + cu) :
    ∀ r : ℕ, 0 < r → c r - t r ≤ c 1 := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h1 : c (k + 1) ≤ c k + c 1 := hc k 1
  have h2 : c k ≤ t (k + 1) := (hBracket k).1
  linarith

/-- Positive lower bound on the asymptotic slope `μ` and `χ = μ / ν` from the
polygonal dimension bound `c_r ≥ r_0 * (r * ν) / n` (CDZ Lemma 2.15). -/
theorem slope_pos_of_polygonal_bound (c : ℕ → ℝ) {μ r0 : ℝ} {ν n : ℕ}
    (hr0 : 0 < r0) (hν : 0 < ν) (hn : 0 < n)
    (hconv : Tendsto (fun r : ℕ => c r / r) atTop (𝓝 μ))
    (hpoly : ∀ r : ℕ, 0 < r → r0 * (ν : ℝ) / n ≤ c r / r) :
    0 < μ / ν := by
  have hle : r0 * (ν : ℝ) / n ≤ μ :=
    ge_of_tendsto hconv
      (eventually_atTop.mpr ⟨1, fun r hr => hpoly r hr⟩)
  have hν' : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < r0 * (ν : ℝ) / n := by positivity
  exact div_pos (lt_of_lt_of_le hpos hle) hν'

/-- Two-column based-loop spectral window: if `c_k = c(y^k)` and `cu_k = c(u y^k)`
satisfy `c_k ≤ cu_k ≤ c_k + c_u` and `k μ ≤ c_k ≤ k μ + c_1 + κ` (for `k ≥ 1`, and
`c_0 = 0`), then for every `k : ℕ`, both `c_k` (degree `k * ν`) and `cu_k`
(degree `k * ν + e`) lie within `C_based := c 1 + κ + c_u + (μ / ν) * e` of
`χ * degree`. -/
theorem basedSpectralWindow (c cu_seq : ℕ → ℝ) (c_u κ μ : ℝ) (e ν : ℕ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hcu_nonneg : 0 ≤ c_u) (hκ_nonneg : 0 ≤ κ)
    (hc0 : c 0 = 0)
    (hc_band : ∀ k : ℕ, 0 < k → k * μ ≤ c k ∧ c k ≤ k * μ + c 1 + κ)
    (hcu_band : ∀ k : ℕ, c k ≤ cu_seq k ∧ cu_seq k ≤ c k + c_u) :
    let χ := μ / ν
    let C_based := max 0 (c 1) + κ + c_u + χ * e
    0 ≤ C_based ∧
    (∀ k : ℕ, |c k - χ * (k * ν : ℕ)| ≤ C_based) ∧
    (∀ k : ℕ, |cu_seq k - χ * (k * ν + e : ℕ)| ≤ C_based) := by
  intro χ C_based
  have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
  have hχ_nonneg : 0 ≤ χ := div_nonneg hμ (Nat.cast_nonneg ν)
  have hC_nonneg : 0 ≤ C_based := by
    dsimp [C_based]
    have : 0 ≤ max 0 (c 1) := le_max_left _ _
    have : 0 ≤ χ * e := mul_nonneg hχ_nonneg (Nat.cast_nonneg e)
    linarith
  refine ⟨hC_nonneg, ?_, ?_⟩
  · intro k
    have hdeg : χ * ((k * ν : ℕ) : ℝ) = (k : ℝ) * μ := by
      push_cast
      dsimp [χ]
      field_simp [hν_ne]
    rw [hdeg, abs_le]
    by_cases hk : k = 0
    · subst hk
      simp [hc0]
      exact hC_nonneg
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      obtain ⟨hlo, hhi⟩ := hc_band k hk_pos
      have hc1_le : c 1 ≤ max 0 (c 1) := le_max_right _ _
      have he_nonneg : 0 ≤ χ * e := mul_nonneg hχ_nonneg (Nat.cast_nonneg e)
      constructor <;> linarith
  · intro k
    have hdeg : χ * ((k * ν + e : ℕ) : ℝ) = (k : ℝ) * μ + χ * e := by
      push_cast
      dsimp [χ]
      field_simp [hν_ne]
    rw [hdeg, abs_le]
    obtain ⟨hlo_cu, hhi_cu⟩ := hcu_band k
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero, zero_mul, zero_add] at hlo_cu hhi_cu ⊢
      rw [hc0] at hlo_cu hhi_cu
      have hc1_nonneg : 0 ≤ max 0 (c 1) := le_max_left _ _
      have he_nonneg : 0 ≤ χ * e := mul_nonneg hχ_nonneg (Nat.cast_nonneg e)
      constructor <;> linarith
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      obtain ⟨hlo, hhi⟩ := hc_band k hk_pos
      have hc1_le : c 1 ≤ max 0 (c 1) := le_max_right _ _
      have he_nonneg : 0 ≤ χ * e := mul_nonneg hχ_nonneg (Nat.cast_nonneg e)
      constructor <;> linarith

end HomotopyCrossGeodesics

#print axioms HomotopyCrossGeodesics.criticalLevelAndThresholdBands
#print axioms HomotopyCrossGeodesics.critLevel_sub_threshold_le_c1
#print axioms HomotopyCrossGeodesics.slope_pos_of_polygonal_bound
#print axioms HomotopyCrossGeodesics.basedSpectralWindow
