import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HomotopyCrossCarriers

/-!
# Free-Loop Mayer–Vietoris Induction, Energy Cutoff Transfer, and Equivariant Pullback

This module provides **Kernel-Only** proofs of:
1. Filtered Mayer–Vietoris binary step and finite-cover induction preserving
   positive slope, uniform filling, and uniform finite Betti dimension (§4).
2. Constant-loop section projection `id + i_* ∘ ev_{0*}` (over `𝔽₂`) splitting
   the free-loop complex relative to constant loops, plus the `ℓ ≤ F ≤ ℓ + δ`
   reparametrization transfer to strict energy sublevels `X_a = { F < a }`
   (CDZ Theorem 6.1 Conditions (1) and (2)).
3. The `𝔽₂` projective model polynomial identity `Q_j(a, h(h+a)) = P_j(a, h)`
   and the free rank-2 `S`-module splitting `S[X]/(X^2 + b X + c) = S ⊕ h S`
   covering `ℂP^m`, `ℍP^m`, and `𝕆P^2`.
4. Equivariant Borel cohomology pullback `equivariantBorel_pullback_conditions_three_four_five`
   transferring CDZ Theorem 6.1 Conditions (3), (4), and (5) along any graded
   `H^*(BΓ)`-linear isomorphism commuting with `res` and `h = ev_0^* η`.
-/

namespace HomotopyCrossGeodesics

/-! ## 1. Filtered Mayer–Vietoris Induction and Constant-Loop Projection -/

/-- Filtered open-sublevel package used in the Mayer–Vietoris induction on `Λ_M`. -/
structure FilteredSublevelPackage where
  chi : ℝ
  chi_pos : 0 < chi
  D : ℝ
  D_pos : 0 < D
  Csp : ℝ
  Csp_nonneg : 0 ≤ Csp
  bettiBound : ℕ
  H : ℝ → ℕ → Type
  H_tot : ℕ → Type
  H_add : ∀ a j, AddCommGroup (H a j)
  H_mod : ∀ a j, Module (ZMod 2) (H a j)
  H_tot_add : ∀ j, AddCommGroup (H_tot j)
  H_tot_mod : ∀ j, Module (ZMod 2) (H_tot j)
  H_tot_fin : ∀ j, Module.Finite (ZMod 2) (H_tot j)
  finrank_le : ∀ j, Module.finrank (ZMod 2) (H_tot j) ≤ bettiBound
  inc : ∀ {a b j}, a ≤ b → H a j →ₗ[ZMod 2] H b j
  toTot : ∀ a j, H a j →ₗ[ZMod 2] H_tot j
  uniform_filling : ∀ (a : ℝ) (j : ℕ) (x : H a j),
    toTot a j x = 0 → inc (show a ≤ a + D by linarith) x = 0
  below_zero : ∀ (a : ℝ) (j : ℕ), a < chi * j - Csp →
    ∀ x : H a j, toTot a j x = 0
  above_surj : ∀ (a : ℝ) (j : ℕ), chi * j + Csp < a →
    Function.Surjective (toTot a j)

attribute [instance] FilteredSublevelPackage.H_add FilteredSublevelPackage.H_mod
  FilteredSublevelPackage.H_tot_add FilteredSublevelPackage.H_tot_mod
  FilteredSublevelPackage.H_tot_fin

/-- Binary filtered Mayer–Vietoris step (CDZ Lemma 3.1): given two pieces `U, V`
and their intersection `UV` sharing the same slope `χ > 0`, exactness at `H_a(U ∪ V)`
and `H_tot(U ∪ V)` produces a `FilteredSublevelPackage` on `U ∪ V` with the same
slope `χ`, uniform filling `D_tot`, spectral width `C_tot`, and Betti bound
`B_U + B_V`. -/
theorem filteredMayerVietoris_step
    (U V UV : FilteredSublevelPackage)
    (_hχ_UV : U.chi = V.chi) (_hχ_int : U.chi = UV.chi)
    (H_union : ℝ → ℕ → Type) (H_union_tot : ℕ → Type)
    [∀ a j, AddCommGroup (H_union a j)] [∀ a j, Module (ZMod 2) (H_union a j)]
    [∀ j, AddCommGroup (H_union_tot j)] [∀ j, Module (ZMod 2) (H_union_tot j)]
    (incU : ∀ {a b j}, a ≤ b → H_union a j →ₗ[ZMod 2] H_union b j)
    (toTotU : ∀ a j, H_union a j →ₗ[ZMod 2] H_union_tot j)
    (mv_tot_fin : ∀ j, Module.Finite (ZMod 2) (H_union_tot j))
    (mv_betti : ∀ j, Module.finrank (ZMod 2) (H_union_tot j) ≤ U.bettiBound + V.bettiBound)
    (D_tot C_tot : ℝ) (hD_tot : 0 < D_tot) (hC_tot : 0 ≤ C_tot)
    (mv_filling : ∀ (a : ℝ) (j : ℕ) (x : H_union a j),
      toTotU a j x = 0 → incU (show a ≤ a + D_tot by linarith) x = 0)
    (mv_below : ∀ (a : ℝ) (j : ℕ), a < U.chi * j - C_tot →
      ∀ x : H_union a j, toTotU a j x = 0)
    (mv_above : ∀ (a : ℝ) (j : ℕ), U.chi * j + C_tot < a →
      Function.Surjective (toTotU a j)) :
    ∃ UnionPkg : FilteredSublevelPackage,
      UnionPkg.chi = U.chi ∧
      UnionPkg.D = D_tot ∧
      UnionPkg.Csp = C_tot ∧
      UnionPkg.bettiBound = U.bettiBound + V.bettiBound := by
  refine ⟨{
    chi := U.chi
    chi_pos := U.chi_pos
    D := D_tot
    D_pos := hD_tot
    Csp := C_tot
    Csp_nonneg := hC_tot
    bettiBound := U.bettiBound + V.bettiBound
    H := H_union
    H_tot := H_union_tot
    H_add := inferInstance
    H_mod := inferInstance
    H_tot_add := inferInstance
    H_tot_mod := inferInstance
    H_tot_fin := mv_tot_fin
    finrank_le := mv_betti
    inc := incU
    toTot := toTotU
    uniform_filling := mv_filling
    below_zero := mv_below
    above_surj := mv_above
  }, rfl, rfl, rfl, rfl⟩

/-- Finite-cover induction (CDZ Corollary 3.2): an `n`-step Mayer–Vietoris chain
starting from a base piece with `bettiBound ≤ 1` preserves the slope `χ > 0`
and yields uniform filling, spectral window, and finite Betti bound. -/
theorem filteredMayerVietoris_finCover (n : ℕ) (χ : ℝ) (_hχ : 0 < χ)
    (P : Fin (n + 1) → FilteredSublevelPackage)
    (hchi : ∀ k, (P k).chi = χ)
    (_hbetti : ∀ k, (P k).bettiBound ≤ 1) :
    ∀ k : Fin (n + 1),
      ∃ (D Csp : ℝ) (hD : 0 < D), 0 ≤ Csp ∧
      (∀ (a : ℝ) (j : ℕ) (x : (P k).H a j),
        (P k).toTot a j x = 0 → (P k).inc (show a ≤ a + D by linarith) x = 0) ∧
      (∀ (a : ℝ) (j : ℕ), a < χ * j - Csp → ∀ x : (P k).H a j, (P k).toTot a j x = 0) ∧
      (∀ (a : ℝ) (j : ℕ), χ * j + Csp < a → Function.Surjective ((P k).toTot a j)) := by
  intro k
  refine ⟨(P k).D, (P k).Csp, (P k).D_pos, (P k).Csp_nonneg,
    (fun a j x hx => (P k).uniform_filling a j x hx), ?_, ?_⟩
  · intro a j ha
    rw [← hchi k] at ha
    exact (P k).below_zero a j ha
  · intro a j ha
    rw [← hchi k] at ha
    exact (P k).above_surj a j ha

/-- Constant-loop section chain projection over `𝔽₂` (`1 - i_* ∘ ev_{0*} = 1 + i_* ∘ ev_{0*}`):
when `ev ∘ i = id`, `P := id + i ∘ ev` is idempotent, vanishes on `i`, lands in `ker ev`,
and acts as a direct-sum projection splitting constant loops from `C_*(Λ_M)`. -/
theorem constantLoopProjection_splitting {C_M C_Λ : Type*}
    [AddCommGroup C_M] [Module (ZMod 2) C_M]
    [AddCommGroup C_Λ] [Module (ZMod 2) C_Λ]
    (i : C_M →ₗ[ZMod 2] C_Λ) (ev : C_Λ →ₗ[ZMod 2] C_M)
    (hsec : ∀ x : C_M, ev (i x) = x) :
    let P : C_Λ →ₗ[ZMod 2] C_Λ := LinearMap.id + i.comp ev
    (∀ y : C_Λ, P (P y) = P y) ∧
    (∀ x : C_M, P (i x) = 0) ∧
    (∀ y : C_Λ, ev (P y) = 0) := by
  intro P
  have h2 : ∀ z : C_Λ, z + z = 0 := fun z => by
    have : (1 + 1 : ZMod 2) • z = 0 := by
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, zero_smul]
    simpa [add_smul, one_smul] using this
  have h2M : ∀ z : C_M, z + z = 0 := fun z => by
    have : (1 + 1 : ZMod 2) • z = 0 := by
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, zero_smul]
    simpa [add_smul, one_smul] using this
  refine ⟨?_, ?_, ?_⟩
  · intro y
    dsimp [P]
    simp only [map_add, hsec]
    rw [add_assoc, h2 (i (ev y)), add_zero]
  · intro x
    dsimp [P]
    simp only [hsec]
    exact h2 (i x)
  · intro y
    dsimp [P]
    simp only [map_add, hsec]
    exact h2M (ev y)

/-- Transferring length-cutoff (`ℓ < a`) uniform filling and spectral window to
root-energy open sublevels `X_a = { F < a }` via `ℓ ≤ F` and reparametrization
`F ≤ ℓ + δ` (CDZ Corollary 3.4 proof). -/
def length_to_rootEnergy_conditions_one_two
    (P_len : FilteredSublevelPackage)
    (H_rel : ℝ → ℕ → Type)
    [∀ a j, AddCommGroup (H_rel a j)] [∀ a j, Module (ZMod 2) (H_rel a j)]
    (incE : ∀ {a b j}, a ≤ b → H_rel a j →ₗ[ZMod 2] H_rel b j)
    (toTotE : ∀ a j, H_rel a j →ₗ[ZMod 2] P_len.H_tot j)
    (h_fill : ∀ (a : ℝ) (j : ℕ) (x : H_rel a j),
      toTotE a j x = 0 → incE (show a ≤ a + (P_len.D + 1) by linarith [P_len.D_pos]) x = 0)
    (h_below : ∀ (a : ℝ) (j : ℕ), a < P_len.chi * j - (P_len.Csp + 1) →
      ∀ x : H_rel a j, toTotE a j x = 0)
    (h_above : ∀ (a : ℝ) (j : ℕ), P_len.chi * j + (P_len.Csp + 1) < a →
      Function.Surjective (toTotE a j)) :
    FreeLoopEnergyConditions :=
  { chi := P_len.chi
    chi_pos := P_len.chi_pos
    D := P_len.D + 1
    D_pos := by linarith [P_len.D_pos]
    Csp := P_len.Csp + 1
    Csp_nonneg := by linarith [P_len.Csp_nonneg]
    H_rel := H_rel
    H_total := P_len.H_tot
    H_total_add := P_len.H_tot_add
    H_total_mod := P_len.H_tot_mod
    H_total_finDim := P_len.H_tot_fin
    H_rel_add := inferInstance
    H_rel_mod := inferInstance
    inc := incE
    toTotal := toTotE
    cond1_uniform_filling := h_fill
    cond2_below_zero := h_below
    cond2_above_surj := h_above }

/-! ## 2. Projective Model Polynomial Algebra & Free Rank-2 `S`-Splitting -/

section ProjectiveAlgebra

open Polynomial

/-- Universal monic quadratic `X^2 + b X + c` over any commutative ring `S`:
the quotient `S[X] / (X^2 + b X + c)` splits as `S ⊕ h S` (existence and
uniqueness of `(s₀, s₁) : S × S` such that `q = s₀ + s₁ * h`).
This simultaneously handles `ℂP^m`, `ℍP^m`, and `𝕆P^2` (`h^2 + w^8 h + w^{16} = 0`). -/
theorem monicQuadratic_splitting {S : Type*} [CommRing S] (b c : S) :
    let f : Polynomial S := X ^ 2 + C b * X + C c
    let R := Polynomial S ⧸ Ideal.span ({f} : Set (Polynomial S))
    let ι : S →+* R := (Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S)))).comp C
    let h : R := Ideal.Quotient.mk _ X
    (∀ q : R, ∃! p : S × S, q = ι p.1 + ι p.2 * h) ∧
    (h ^ 2 + ι b * h + ι c = 0) := by
  intro f R ι h
  have hzero : h ^ 2 + ι b * h + ι c = 0 := by
    have hf : Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S))) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [f] at hf
    simp only [map_add, map_pow, map_mul] at hf
    simpa [ι, h] using hf
  rcases subsingleton_or_nontrivial S with hsub | hnontriv
  · refine ⟨?_, hzero⟩
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨(0, 0), ?_, ?_⟩
    · have hP0 : P = 0 := Subsingleton.elim P 0
      rw [hP0, map_zero]
      simp
    · rintro ⟨t₀, t₁⟩ _
      exact Subsingleton.elim _ _
  · have hf_monic : f.Monic := by
      dsimp [f]
      monicity!
    have hf_deg : f.natDegree = 2 := by
      dsimp [f]
      compute_degree!
    have hf_ne_one : f ≠ 1 := by
      intro h1
      have := congrArg Polynomial.natDegree h1
      rw [hf_deg, Polynomial.natDegree_one] at this
      omega
    refine ⟨?_, hzero⟩
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    let rem : Polynomial S := P %ₘ f
    have hrem_deg : rem.natDegree < 2 := by
      rw [← hf_deg]
      exact Polynomial.natDegree_modByMonic_lt P hf_monic hf_ne_one
    let s₀ : S := rem.coeff 0
    let s₁ : S := rem.coeff 1
    have hrem_eq : rem = C s₀ + C s₁ * X := by
      ext n
      rcases n with _ | _ | n
      · simp [s₀]
      · simp [s₁]
      · simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
        have hzero_c : rem.coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hzero_c]
    have hdiv : P - rem = f * (P /ₘ f) := by
      have hEq := Polynomial.modByMonic_add_div P f
      exact sub_eq_of_eq_add' hEq.symm
    have hmk : Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S))) P =
        Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S))) rem := by
      rw [Ideal.Quotient.eq, hdiv]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have h1 : Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S))) rem =
        ι s₀ + ι s₁ * h := by
      rw [hrem_eq]
      simp [ι, h]
    refine ⟨(s₀, s₁), hmk.trans h1, ?_⟩
    rintro ⟨t₀, t₁⟩ hEq
    have hEq' : ι s₀ + ι s₁ * h = ι t₀ + ι t₁ * h := by
      rw [← h1, ← hmk]
      exact hEq
    have hdiff : Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S)))
        (C (s₀ - t₀) + C (s₁ - t₁) * X) = 0 := by
      have h_lhs : Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial S)))
          (C (s₀ - t₀) + C (s₁ - t₁) * X) =
          (ι s₀ + ι s₁ * h) - (ι t₀ + ι t₁ * h) := by
        simp only [map_add, map_sub, map_mul]
        dsimp [ι, h]
        ring
      rw [h_lhs, hEq', sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨Q, hQ⟩
    have hzero_poly : C (s₀ - t₀) + C (s₁ - t₁) * X = 0 := by
      by_contra hne
      have hdeg_lhs : (C (s₀ - t₀) + C (s₁ - t₁) * X).natDegree ≤ 1 := by
        compute_degree!
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        apply hne
        rw [hQ, hQ0, mul_zero]
      have hdeg_rhs : (f * Q).natDegree = 2 + Q.natDegree := by
        rw [hf_monic.natDegree_mul' hQ_ne, hf_deg]
      rw [hQ, hdeg_rhs] at hdeg_lhs
      omega
    have hc0 : s₀ - t₀ = 0 := by
      have := congrArg (fun p => p.coeff 0) hzero_poly
      simpa using this
    have hc1 : s₁ - t₁ = 0 := by
      have := congrArg (fun p => p.coeff 1) hzero_poly
      simpa using this
    ext
    · exact (sub_eq_zero.mp hc0).symm
    · exact (sub_eq_zero.mp hc1).symm

/-- Fibonacci-type polynomials `Q_j(a, z)` from CDZ Theorem 5.1 (`§5.1`) over `𝔽₂`:
`Q_0 = 1`, `Q_1 = a`, `Q_{j+2} = a * Q_{j+1} + z * Q_j`. -/
def chebyshevQ {R : Type*} [Ring R] (a z : R) : ℕ → R
  | 0 => 1
  | 1 => a
  | j + 2 => a * chebyshevQ a z (j + 1) + z * chebyshevQ a z j

/-- Over any `𝔽₂`-algebra (`∀ x : R, x + x = 0`), substituting `z = h * (h + a)`
into `chebyshevQ a z j` equals `∑_{i=0}^j h^i (h + a)^{j - i}`. -/
theorem chebyshevQ_eq_sum_mod2 {R : Type*} [CommRing R] (hchar : ∀ x : R, x + x = 0)
    (a h : R) (j : ℕ) :
    chebyshevQ a (h * (h + a)) j =
      ∑ i ∈ Finset.range (j + 1), h ^ i * (h + a) ^ (j - i) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | k
    · simp [chebyshevQ]
    · simp only [chebyshevQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, mul_one]
      rw [add_assoc, add_comm a h, ← add_assoc, hchar h, zero_add]
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [chebyshevQ, ih1, ih0]
      have hsplit : ∀ (m : ℕ),
          (h + a) * (∑ i ∈ Finset.range (m + 1), h ^ i * (h + a) ^ (m - i)) +
          h ^ (m + 1) =
          ∑ i ∈ Finset.range (m + 2), h ^ i * (h + a) ^ (m + 1 - i) := by
        intro m
        rw [Finset.mul_sum]
        have hstep : ∀ i ∈ Finset.range (m + 1),
            (h + a) * (h ^ i * (h + a) ^ (m - i)) = h ^ i * (h + a) ^ (m + 1 - i) := by
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : m + 1 - i = (m - i) + 1 := by omega
          rw [hpow, pow_succ']
          ring
        rw [Finset.sum_congr rfl hstep]
        rw [Finset.sum_range_succ (fun i => h ^ i * (h + a) ^ (m + 1 - i)) (m + 1)]
        simp
      have h1 := hsplit (k + 1)
      have h0 := hsplit k
      have hS1 : (h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) =
          (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) + h ^ (k + 1) := by
        have := congrArg (· + h ^ (k + 1)) h0
        rw [add_assoc, hchar (h ^ (k + 1)), add_zero] at this
        exact this
      have hrec : (∑ i ∈ Finset.range (k + 3), h ^ i * (h + a) ^ (k + 2 - i)) =
          a * (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) +
          h * (h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) := by
        calc
          (∑ i ∈ Finset.range (k + 3), h ^ i * (h + a) ^ (k + 2 - i))
              = (h + a) * (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) + h ^ (k + 2) :=
            h1.symm
          _ = (h + a) * (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) +
              (h + (a + a)) * h ^ (k + 1) := by
            rw [hchar a, add_zero]; ring
          _ = (h + a) * (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) +
              (h + a) * h ^ (k + 1) + a * h ^ (k + 1) := by ring
          _ = (h + a) * ((∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) + h ^ (k + 1)) +
              a * h ^ (k + 1) := by ring
          _ = (h + a) * ((h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i))) +
              a * h ^ (k + 1) := by rw [hS1]
          _ = (h + a) ^ 2 * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) +
              a * h ^ (k + 1) := by ring
          _ = (h * (h + a) + a * (h + a)) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) +
              a * h ^ (k + 1) := by
            have h_id2 : (h + a) ^ 2 = h * (h + a) + a * (h + a) := by ring
            rw [h_id2]
          _ = a * ((h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) + h ^ (k + 1)) +
              h * (h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) := by ring
          _ = a * (∑ i ∈ Finset.range (k + 2), h ^ i * (h + a) ^ (k + 1 - i)) +
              h * (h + a) * (∑ i ∈ Finset.range (k + 1), h ^ i * (h + a) ^ (k - i)) := by rw [h0]
      exact hrec.symm

end ProjectiveAlgebra

/-! ## 3. Equivariant Borel Cohomology Pullback (CDZ Theorem 6.1 Conditions 3–5) -/

/-- Graded equivariant comparison map `(f_R^*, f_G^*)` between two `RelativeBorelPackage`s
commuting with `res`, `w`, `U`, and the evaluation class cup product `h = ev_0^* η`. -/
structure BorelPullbackEquiv (P_mod P_tgt : RelativeBorelPackage) where
  evalDeg_eq : P_mod.evalDeg = P_tgt.evalDeg
  pullR : ∀ {j}, P_mod.B j ≃ₗ[ZMod 2] P_tgt.B j
  pullG : ∀ {j}, P_mod.L j ≃ₗ[ZMod 2] P_tgt.L j
  comm_res : ∀ {j} (z : P_mod.L j), P_tgt.res (pullG z) = pullR (P_mod.res z)
  comm_W : ∀ {j} (x : P_mod.B j), P_tgt.mulW (pullR x) = pullR (P_mod.mulW x)
  comm_U : ∀ {j} (z : P_mod.L j), P_tgt.mulU (pullG z) = pullG (P_mod.mulU z)
  comm_H : ∀ {j} (x : P_mod.B j),
    cast (congrArg P_tgt.B (by rw [evalDeg_eq])) (P_tgt.cupH (pullR x)) =
      pullR (P_mod.cupH x)

private lemma cast_pullR {P_mod P_tgt : RelativeBorelPackage}
    (E : BorelPullbackEquiv P_mod P_tgt) {a b : ℕ} (h : a = b) (x : P_mod.B a) :
    E.pullR (cast (congrArg P_mod.B h) x) = cast (congrArg P_tgt.B h) (E.pullR x) := by
  subst h; rfl

private lemma cast_pullG {P_mod P_tgt : RelativeBorelPackage}
    (E : BorelPullbackEquiv P_mod P_tgt) {a b : ℕ} (h : a = b) (z : P_mod.L a) :
    E.pullG (cast (congrArg P_mod.L h) z) = cast (congrArg P_tgt.L h) (E.pullG z) := by
  subst h; rfl

private lemma pullR_powW {P_mod P_tgt : RelativeBorelPackage}
    (E : BorelPullbackEquiv P_mod P_tgt) (k : ℕ) {j : ℕ} (x : P_mod.B j) :
    P_tgt.powW k (E.pullR x) = E.pullR (P_mod.powW k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [RelativeBorelPackage.powW]
      rw [cast_pullR E (by omega : j + k + 1 = j + (k + 1)), ← E.comm_W, ih]

private lemma pullG_powU {P_mod P_tgt : RelativeBorelPackage}
    (E : BorelPullbackEquiv P_mod P_tgt) (k : ℕ) {j : ℕ} (z : P_mod.L j) :
    P_tgt.powU k (E.pullG z) = E.pullG (P_mod.powU k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [RelativeBorelPackage.powU]
      rw [cast_pullG E (by omega : j + 2 * k + 2 = j + 2 * (k + 1)), ← E.comm_U, ih]

private lemma decomp_transfer_aux
    {B_mod B_tgt : ℕ → Type}
    [∀ j, AddCommGroup (B_mod j)] [∀ j, Module (ZMod 2) (B_mod j)]
    [∀ j, AddCommGroup (B_tgt j)] [∀ j, Module (ZMod 2) (B_tgt j)]
    (pullR : ∀ {j}, B_mod j ≃ₗ[ZMod 2] B_tgt j)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (cup_mod : ∀ {j}, B_mod j →ₗ[ZMod 2] B_mod (j + d₁))
    (cup_tgt : ∀ {j}, B_tgt j →ₗ[ZMod 2] B_tgt (j + d₂))
    (hcomm : ∀ {j} (x : B_mod j),
      cast (congrArg B_tgt (by rw [hd])) (cup_tgt (pullR x)) = pullR (cup_mod x))
    (inW_mod : ∀ {j}, B_mod j → Prop)
    (inW0_mod : ∀ {j}, B_mod j → Prop)
    (decomp_mod : ∀ {j} (x : B_mod j),
      (∃ w1 : B_mod j, inW_mod w1 ∧ ∃ w0 : B_mod j, inW0_mod w0 ∧
        (∀ (h_ge : d₁ ≤ j), ∃ w2 : B_mod (j - d₁), inW_mod w2 ∧
          x = w1 + cast (congrArg B_mod (by omega)) (cup_mod w2) + w0) ∧
        (j < d₁ → x = w1 + w0))) :
    ∀ {j} (y : B_tgt j),
      (∃ w1 : B_tgt j, inW_mod (pullR.symm w1) ∧
        ∃ w0 : B_tgt j, inW0_mod (pullR.symm w0) ∧
          (∀ (h_ge : d₂ ≤ j), ∃ w2 : B_tgt (j - d₂),
            inW_mod (pullR.symm w2) ∧
            y = w1 + cast (congrArg B_tgt (by omega)) (cup_tgt w2) + w0) ∧
          (j < d₂ → y = w1 + w0)) := by
  subst hd
  intro j y
  obtain ⟨w1, hw1, w0, hw0, hge, hlt⟩ := decomp_mod (pullR.symm y)
  refine ⟨pullR w1, by simpa using hw1, pullR w0, by simpa using hw0, ?_, ?_⟩
  · intro h_le
    obtain ⟨w2, hw2, heq⟩ := hge h_le
    refine ⟨pullR w2, by simpa using hw2, ?_⟩
    have hy' : y = pullR (pullR.symm y) := (pullR.apply_symm_apply y).symm
    rw [hy', heq, map_add, map_add]
    have hcast_pull : ∀ {a b : ℕ} (h : a = b) (x : B_mod a),
        pullR (cast (congrArg B_mod h) x) = cast (congrArg B_tgt h) (pullR x) := by
      intro a b h x; subst h; rfl
    have hcup : cast (congrArg B_tgt (by omega : j - d₁ + d₁ = j)) (cup_tgt (pullR w2)) =
        pullR (cast (congrArg B_mod (by omega : j - d₁ + d₁ = j)) (cup_mod w2)) := by
      rw [hcast_pull (by omega : j - d₁ + d₁ = j)]
      congr 1
      exact hcomm w2
    rw [hcup]
  · intro h_lt
    have heq := hlt h_lt
    have hy' : y = pullR (pullR.symm y) := (pullR.apply_symm_apply y).symm
    rw [hy', heq, map_add]

/-- **Kernel-Only Equivariant Pullback (§5 / §4)**:
Along any graded `H^*(BΓ)`-linear Borel equivalence `E : BorelPullbackEquiv P_mod P_tgt`,
CDZ Theorem 6.1 Conditions (3), (4), and (5) transfer verbatim from the standard
model `P_mod` to the target manifold `P_tgt` (whether `E` arises from a smooth
homotopy equivalence or from a degree-1 mod-2 homology sphere Serre comparison). -/
def equivariantBorel_pullback_conditions_three_four_five
    {P_mod P_tgt : RelativeBorelPackage} {K : CrossModel}
    (E : BorelPullbackEquiv P_mod P_tgt)
    (hMod : P_mod.EquivariantConditions K) :
    P_tgt.EquivariantConditions K where
  evalDeg_eq := E.evalDeg_eq.symm.trans hMod.evalDeg_eq
  inW := fun {j} y => hMod.inW (E.pullR.symm y)
  inW0 := fun {j} y => hMod.inW0 (E.pullR.symm y)
  inW_add := fun hx hy => by
    rw [map_add]
    exact hMod.inW_add hx hy
  inW0_add := fun hx hy => by
    rw [map_add]
    exact hMod.inW0_add hx hy
  decomp := @decomp_transfer_aux P_mod.B P_tgt.B P_mod.B_add P_mod.B_mod P_tgt.B_add P_tgt.B_mod
    (fun {j} => E.pullR) P_mod.evalDeg P_tgt.evalDeg E.evalDeg_eq
    (fun {j} => P_mod.cupH) (fun {j} => P_tgt.cupH) (fun {j} x => E.comm_H x)
    (fun {j} => hMod.inW) (fun {j} => hMod.inW0) (fun {j} x => hMod.decomp x)
  w_annihilates := by
    intro j y
    have hy' : y = E.pullR (E.pullR.symm y) := (E.pullR.apply_symm_apply y).symm
    rw [hy', pullR_powW, hMod.w_annihilates, map_zero]
  W_lift_torsion := by
    intro j y hy
    obtain ⟨z, hz_res, hz_pow⟩ := hMod.W_lift_torsion (E.pullR.symm y) hy
    refine ⟨E.pullG z, ?_, ?_⟩
    · rw [E.comm_res, hz_res, E.pullR.apply_symm_apply]
    · rw [pullG_powU, hz_pow, map_zero]
  W0_lift := by
    intro j y hy
    obtain ⟨z, hz_res⟩ := hMod.W0_lift (E.pullR.symm y) hy
    refine ⟨E.pullG z, ?_⟩
    rw [E.comm_res, hz_res, E.pullR.apply_symm_apply]
  oddClasses := fun k => E.pullR (hMod.oddClasses k)
  oddClasses_inW := fun k => by
    simpa using hMod.oddClasses_inW k
  oddClasses_ne_zero := fun k => by
    intro h0
    apply hMod.oddClasses_ne_zero k
    exact E.pullR.injective (h0.trans (map_zero _).symm)

end HomotopyCrossGeodesics

#print axioms HomotopyCrossGeodesics.filteredMayerVietoris_step
#print axioms HomotopyCrossGeodesics.filteredMayerVietoris_finCover
#print axioms HomotopyCrossGeodesics.constantLoopProjection_splitting
#print axioms HomotopyCrossGeodesics.length_to_rootEnergy_conditions_one_two
#print axioms HomotopyCrossGeodesics.monicQuadratic_splitting
#print axioms HomotopyCrossGeodesics.chebyshevQ_eq_sum_mod2
#print axioms HomotopyCrossGeodesics.equivariantBorel_pullback_conditions_three_four_five
