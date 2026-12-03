import HomotopyCrossGateStatements

/-!
# Reference-Gated Headline Endpoints for Closed Geodesics on Homotopy CROSSes

This module declares the **six audited external Reference Gates** matching
the pure `Prop` specifications in `HomotopyCrossGateStatements.lean` and
assembles them **exclusively through our Kernel-Only theorems** from:
- `HomotopyCrossCriticalBands` (`criticalLevelAndThresholdBands`,
  `critLevel_sub_threshold_le_c1`, `slope_pos_of_polygonal_bound`,
  `basedSpectralWindow`);
- `HomotopyCrossDegreeCompensation` (`ghProduct_pullback_mod2_of_integral_lift`,
  `FilteredF2LoopComplex.rightCut_unit_recovery`,
  `FilteredF2LoopComplex.uniformFilling_of_fixedDegreeBounds`);
- `HomotopyCrossFreeLoopAndEquivariant` (`filteredMayerVietoris_finCover`,
  `length_to_rootEnergy_conditions_one_two`,
  `equivariantBorel_pullback_conditions_three_four_five`).

**Explicit Gate Prohibition Check:** None of the six axioms assumes
degree-independent uniform filling on the target manifold, degree-`0` unit
recovery on the target, `c_r - t_r ≤ c_1` compensation, filtered Mayer–Vietoris
on the target, equivariant pullback of `(W, W₀, w^{N_w}, U^{N_U}, X_{2j+1})`,
or infinitude of prime closed geodesics directly from the homotopy hypothesis.
-/

open Bundle Set Manifold CategoryTheory
open scoped ContDiff Topology ContinuousMap

namespace HomotopyCrossReferenceGate

open HomotopyCrossGeodesics

/-! ## Audited External Reference Gates (6 Declared Axioms) -/

/-- Gate 1 (`RG-CLIVIO-2025V1-COR-4-5-GH-NATURALITY`):
Clivio, *Naturality of the Goresky–Hingston coproduct*, `arXiv:2510.23812v1`
(October 2025), Prop. 2.12 & Cor. 4.3–4.5 (**unverified preprint**). -/
axiom rg_clivio_cor45_gh_naturality : ClivioCor45GhNaturalityStatement

/-- Gate 2 (`RG-CDZ-2026V2-MODEL-COHOMOLOGY-AND-BOREL`):
James (1955), Eilenberg–Moore (1966), and Chen–Deng–Zhang `arXiv:2610.21054v2`
(28 Nov 2026), §2.3 Lemma 2.10 & Prop. 2.11, §4 Prop. 4.1, §5 Thm. 5.1
(**mixed: James/EM published; CDZ v2 unverified preprint**). -/
axiom rg_cdz_model_cohomology_and_borel : CdzModelCohomologyAndBorelStatement

/-- Gate 3 (`RG-CDZ-2026V2-PROP-2-8-CUT-OPERATORS`):
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §§2.1–2.2 Prop. 2.4 & Prop. 2.8,
§2.4 Lemmas 2.13–2.15 & App. A (**unverified preprint**). -/
axiom rg_cdz_prop28_target_cut : CdzProp28TargetCutStatement

/-- Gate 4 (`RG-BMW-2026-GAFA-THM-4-1-FIXED-DEGREE-FILLING`):
Block–Manin–Weinberger, *Geom. Funct. Anal.* (2026), DOI `10.1007/s00039-026-00752-2`
(`arXiv:2505.16907v2` §4 Thm. 4.1(ii); CDZ Lemma 2.17) — **published & peer-reviewed**. -/
axiom rg_bmw_thm41_fixed_degree_filling : BmwThm41FixedDegreeFillingStatement

/-- Gate 5 (`RG-CDZ-2026V2-THM-3-3-GOOD-COVER-BRIDGE`):
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §3 Thm. 3.3 & Cor. 3.4
(**unverified preprint**). -/
axiom rg_cdz_thm33_good_cover_bridge : CdzThm33GoodCoverBridgeStatement

/-- Gate 6 (`RG-CDZ-2026V2-THM-6-1-FINITE-PRIME-CRITERION`):
Chen–Deng–Zhang `arXiv:2610.21054v2` (28 Nov 2026), §6 Thm. 6.1
(**unverified preprint**). -/
axiom rg_cdz_thm61_finite_prime_criterion : CdzThm61FinitePrimeCriterionStatement

/-! ## Kernel-Only Assembly of CDZ Theorem 6.1 Hypotheses (1)–(5) -/

/-- Assemble all five hypotheses `(1)–(5)` of CDZ v2 Theorem 6.1 on `(M, g)`
by combining the six external gates **exclusively** through our Kernel-Only
theorems (`ghProduct_pullback_mod2_of_integral_lift`, `critLevel_sub_threshold_le_c1`,
`criticalLevelAndThresholdBands`, `slope_pos_of_polygonal_bound`, `basedSpectralWindow`,
`rightCut_unit_recovery`, `uniformFilling_of_fixedDegreeBounds`,
`filteredMayerVietoris_finCover`, `length_to_rootEnergy_conditions_one_two`,
and `equivariantBorel_pullback_conditions_three_four_five`). -/
noncomputable def cdzHypotheses_of_targetManifold_refGated
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M)
    (hHyp : TargetManifoldHypothesis M K) :
    CdzTheorem61Hypotheses K := by
  classical
  -- Step 1: Clivio integral naturality + Kernel-Only UCT mod-2 GH naturality.
  have hClivio : Nonempty ClivioIntegralTransportData :=
    rg_clivio_cor45_gh_naturality M K hHyp
  let d : ClivioIntegralTransportData := Classical.choice hClivio
  have hGH : ∀ a b : d.CohP, d.f_pull (d.ghP a b) = d.ghM (d.f_pull a) (d.f_pull b) :=
    ghProduct_pullback_mod2_of_integral_lift
      d.f_star d.f_out_star d.f_pull d.f_out_pull
      d.HM_int d.HP_int d.OutM_int d.OutP_int
      d.f_star_int d.f_out_star_int d.redH_M d.redH_P d.redOut_M d.redOut_P
      d.coprod_int_M d.coprod_int_P d.coprod_M d.coprod_P
      d.pairM d.pairP d.pairHM d.pairHP d.extProdM d.extProdP d.ghM d.ghP
      d.h_red_surj d.h_red_comm_H d.h_red_comm_Out d.h_coprod_red_M d.h_coprod_red_P
      d.h_clivio_int d.h_ext_nat d.h_pair_nat_H d.h_pair_nat_Out
      d.h_gh_def_M d.h_gh_def_P d.h_pair_ext
  -- Step 2: Target cut infrastructure (CDZ Prop 2.8, Lemmas 2.13–2.15).
  have hInfra : Nonempty (TargetCutInfrastructure K) :=
    rg_cdz_prop28_target_cut M K g d hHyp hGH
  let infra : TargetCutInfrastructure K := Classical.choice hInfra
  -- Step 3: Kernel-Only length-compensation gap `c_r - t_r ≤ c_1` and Fekete bands.
  have hGap : ∀ r : ℕ, 0 < r → infra.c r - infra.t r ≤ infra.c 1 :=
    critLevel_sub_threshold_le_c1 infra.c infra.t infra.cu infra.hc_subadd infra.ht_bracket
  have hEx :=
    criticalLevelAndThresholdBands infra.c infra.t infra.cu infra.κ
      infra.hc0 infra.hc_nonneg infra.hc_subadd infra.ht_bracket hGap infra.ht_superadd
  let μ : ℝ := Classical.choose hEx
  have hEx_spec := Classical.choose_spec hEx
  have hμ_conv := hEx_spec.1
  have hBands := hEx_spec.2.2
  -- Step 4: Kernel-Only positive slope `χ = μ / ν > 0` and two-column spectral window.
  have hχ_pos : 0 < μ / K.nu :=
    slope_pos_of_polygonal_bound infra.c infra.hr0_pos K.nu_pos
      (Nat.lt_of_lt_of_le (by omega) K.two_le_dim) hμ_conv infra.hc_poly
  have hμ_nonneg : 0 ≤ μ := by
    have hν' : (0 : ℝ) < K.nu := Nat.cast_pos.mpr K.nu_pos
    have hmul : 0 < (μ / K.nu) * K.nu := mul_pos hχ_pos hν'
    have hμ_pos : 0 < μ := by
      rwa [div_mul_cancel₀ _ hν'.ne'] at hmul
    exact le_of_lt hμ_pos
  have hWin := basedSpectralWindow infra.c infra.cu_seq infra.cu infra.κ μ K.e K.nu
    K.nu_pos hμ_nonneg infra.hcu_nonneg infra.hκ_nonneg infra.hc0
    (fun k hk => (hBands k hk).1) infra.hcu_bracket
  let χ : ℝ := μ / K.nu
  let C_based : ℝ := max 0 (infra.c 1) + infra.κ + infra.cu + χ * K.e
  have hC_based_nonneg : 0 ≤ C_based := hWin.1
  -- Step 5: BMW fixed-degree filling bounds (for `b < K.nu`) + Kernel-Only unit recovery
  -- + Kernel-Only degree-independent filling `D_ell` (Lemma 2.16 & Prop 2.18).
  let C : ℕ → ℝ := fun b => Classical.choose (rg_bmw_thm41_fixed_degree_filling infra.L b)
  have hC : ∀ b < K.nu, infra.L.HasDegreeFillingBound b (C b) := fun b _ =>
    Classical.choose_spec (rg_bmw_thm41_fixed_degree_filling infra.L b)
  have hRightUnit : ∀ (r : ℕ) (hr : 1 ≤ r),
      ∃ v : infra.L.C 1,
        infra.L.d 0 v =
          (infra.pkg r hr).cutR
            (cast (congrArg infra.L.C (by omega : r * K.nu = 0 + r * K.nu)) (infra.Yr r hr)) +
          infra.L.one ∧
        infra.L.suppLt v (infra.c 1 + infra.κ + C 0 + 2 * infra.ε) := by
    intro r hr
    have hp : r * K.nu - (K.dim - 1) < r * K.nu := by
      have : 1 ≤ r * K.nu := Nat.mul_pos hr K.nu_pos
      have := K.two_le_dim
      omega
    have hbd := FilteredF2LoopComplex.rightCut_unit_recovery infra.L K.nu_pos hr hp
      (infra.pkg r hr) (infra.Yr r hr) (infra.hYr_cyc r hr)
      (infra.Yr (r + 1) (by omega)) (infra.hYr_cyc (r + 1) (by omega))
      (infra.hYr_nonbd (r + 1) (by omega)) (infra.conn_coeff r hr)
      (infra.hRight_conn r hr) (infra.hLeft_prod r hr)
    have hpos_rhs : 0 < infra.c 1 + infra.κ + 2 * infra.ε := by
      have := infra.hc_nonneg 1
      have := infra.hκ_nonneg
      have := infra.hε_pos
      linarith
    obtain ⟨v, hv_bd, hv_supp⟩ :=
      (hC 0 K.nu_pos).2 hpos_rhs hbd (infra.hRight_supp r hr)
    refine ⟨v, hv_bd, infra.L.suppLt_mono (by linarith) hv_supp⟩
  let v' : ∀ (r : ℕ) (hr : 1 ≤ r), infra.L.C 1 := fun r hr =>
    Classical.choose (hRightUnit r hr)
  have hv'_bd : ∀ (r : ℕ) (hr : 1 ≤ r),
      infra.L.d 0 (v' r hr) =
        (infra.pkg r hr).cutR
          (cast (congrArg infra.L.C (by omega : r * K.nu = 0 + r * K.nu)) (infra.Yr r hr)) +
        infra.L.one := fun r hr => (Classical.choose_spec (hRightUnit r hr)).1
  have hv'_supp : ∀ (r : ℕ) (hr : 1 ≤ r),
      infra.L.suppLt (v' r hr) (infra.c 1 + infra.κ + C 0 + 2 * infra.ε) :=
    fun r hr => (Classical.choose_spec (hRightUnit r hr)).2
  have hUnif := FilteredF2LoopComplex.uniformFilling_of_fixedDegreeBounds infra.L
    K.nu_pos K.two_le_dim C hC infra.c infra.t infra.κ infra.ε
    infra.hκ_nonneg infra.hε_pos infra.hε_lt hGap
    infra.Yr infra.hYr_cyc infra.hYr_supp infra.pkg v' hv'_bd hv'_supp
  let hne : (Finset.range K.nu).Nonempty := ⟨0, Finset.mem_range.mpr K.nu_pos⟩
  let D_ell : ℝ := max 0 (infra.c 1) + infra.κ + (Finset.range K.nu).sup' hne C + 1
  have hD_ell_pos : 0 < D_ell := hUnif.1
  -- Step 6: Good-cover free-loop bridge + Kernel-Only Mayer–Vietoris & energy transfer (1)–(2).
  have hGC : Nonempty (GoodCoverFreeLoopBridge K D_ell χ C_based) :=
    rg_cdz_thm33_good_cover_bridge M K g D_ell χ C_based hD_ell_pos hχ_pos hC_based_nonneg hHyp
  let gc : GoodCoverFreeLoopBridge K D_ell χ C_based := Classical.choice hGC
  have _hMV := filteredMayerVietoris_finCover gc.coverLen χ hχ_pos gc.pieces gc.pieces_chi gc.pieces_betti
  have hchi0 : (gc.pieces ⟨0, Nat.zero_lt_succ _⟩).chi = χ := gc.pieces_chi _
  let energyConds : FreeLoopEnergyConditions :=
    length_to_rootEnergy_conditions_one_two
      (gc.pieces ⟨0, Nat.zero_lt_succ _⟩) gc.H_rel_energy gc.incE gc.toTotE
      gc.h_fill_E
      (fun a j ha => gc.h_below_E a j (by rwa [hchi0] at ha))
      (fun a j ha => gc.h_above_E a j (by rwa [hchi0] at ha))
  -- Step 7: Model Borel decomposition + Kernel-Only equivariant pullback (3)–(5).
  have hBorelEx := rg_cdz_model_cohomology_and_borel M K hHyp
  let P_mod : RelativeBorelPackage := Classical.choose hBorelEx
  have hBorelEx1 := Classical.choose_spec hBorelEx
  let P_tgt : RelativeBorelPackage := Classical.choose hBorelEx1
  have hBorelEx2 := Classical.choose_spec hBorelEx1
  let eqv : BorelPullbackEquiv P_mod P_tgt := Classical.choose hBorelEx2
  have hModEquiv : P_mod.EquivariantConditions K :=
    Classical.choice (Classical.choose_spec hBorelEx2)
  let tgtEquiv : P_tgt.EquivariantConditions K :=
    equivariantBorel_pullback_conditions_three_four_five eqv hModEquiv
  exact
    { energyConds := energyConds
      borel := P_tgt
      equivConds := tgtEquiv }

/-- General Reference-Gated infinitude of geometrically distinct prime closed
`g`-geodesics under `TargetManifoldHypothesis M K`. -/
theorem infinitelyManyPrimeClosedGeodesics_of_targetHypothesis_refGated
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M)
    (hHyp : TargetManifoldHypothesis M K) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 K.dim) g :=
  rg_cdz_thm61_finite_prime_criterion M K g
    ⟨cdzHypotheses_of_targetManifold_refGated M K g hHyp⟩

/-! ## Headline Reference-Gated Geometric Endpoints -/

/-- **Unified CROSS Endpoint (`S^n`, `ℂP^m`, `ℍP^m`, `𝕆P^2`)**:
Every closed smooth manifold `M` homotopy equivalent to `K.ModelSpace` carries
infinitely many geometrically distinct prime closed `g`-geodesics for every
smooth Riemannian metric `g` (allowing degenerate closed geodesics and exotic
smooth structures). -/
theorem infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (K : CrossModel)
    [ChartedSpace (EuclideanSpace ℝ (Fin K.dim)) M]
    [IsManifold (𝓡 K.dim) ∞ M]
    (g : SmoothMetric (𝓡 K.dim) M)
    (hequiv : M ≃ₕ K.ModelSpace) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 K.dim) g :=
  infinitelyManyPrimeClosedGeodesics_of_targetHypothesis_refGated M K g
    (TargetManifoldHypothesis.ofHomotopyEquiv hequiv)

/-- **Homotopy Sphere Endpoint (`S^n`, `n ≥ 2`)**, including exotic smooth spheres
in dimension `n ≥ 4`. -/
theorem infinitelyManyPrimeClosedGeodesics_homotopySphere_refGated
    (n : ℕ) (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [instC : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [instM : IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric (𝓡 n) M)
    (hequiv : M ≃ₕ SphereSpace n) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 n) g :=
  @infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
    M _ _ _ _ _ (CrossModel.sphere n hn) instC instM g hequiv

/-- **Standard Sphere Sanity Endpoint**: instantiates `M = SphereSpace n`
directly via `ContinuousMap.HomotopyEquiv.refl`, witnessing non-vacuity of the
manifold typeclasses for every `n ≥ 2`. -/
theorem infinitelyManyPrimeClosedGeodesics_standardSphere_refGated
    (n : ℕ) (hn : 2 ≤ n)
    (g : SmoothMetric (𝓡 n) (SphereSpace n)) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 n) g := by
  have : ConnectedSpace (SphereSpace n) := connectedSpace_sphereSpace (by omega)
  exact infinitelyManyPrimeClosedGeodesics_homotopySphere_refGated n hn (SphereSpace n) g
    (ContinuousMap.HomotopyEquiv.refl (SphereSpace n))

/-- **Homotopy Complex Projective Space Endpoint (`ℂP^m`, `m ≥ 2`)**. -/
theorem infinitelyManyPrimeClosedGeodesics_homotopyComplexProj_refGated
    (m : ℕ) (hm : 2 ≤ m)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [instC : ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]
    [instM : IsManifold (𝓡 (2 * m)) ∞ M]
    (g : SmoothMetric (𝓡 (2 * m)) M)
    (hequiv : M ≃ₕ ComplexProjSpace m) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 (2 * m)) g :=
  @infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
    M _ _ _ _ _ (CrossModel.complexProj m hm) instC instM g hequiv

/-- **Homotopy Quaternionic Projective Space Endpoint (`ℍP^m`, `m ≥ 2`)**. -/
theorem infinitelyManyPrimeClosedGeodesics_homotopyQuaternionicProj_refGated
    (m : ℕ) (hm : 2 ≤ m)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [instC : ChartedSpace (EuclideanSpace ℝ (Fin (4 * m))) M]
    [instM : IsManifold (𝓡 (4 * m)) ∞ M]
    (g : SmoothMetric (𝓡 (4 * m)) M)
    (hequiv : M ≃ₕ QuaternionicProjSpace m) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 (4 * m)) g :=
  @infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
    M _ _ _ _ _ (CrossModel.quaternionicProj m hm) instC instM g hequiv

/-- **Homotopy Cayley Plane Endpoint (`𝕆P^2`, `dim = 16`)**. -/
theorem infinitelyManyPrimeClosedGeodesics_homotopyCayleyPlane_refGated
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [instC : ChartedSpace (EuclideanSpace ℝ (Fin 16)) M]
    [instM : IsManifold (𝓡 16) ∞ M]
    (g : SmoothMetric (𝓡 16) M)
    (hequiv : M ≃ₕ CayleyPlaneSpace) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 16) g :=
  @infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
    M _ _ _ _ _ CrossModel.cayleyPlane instC instM g hequiv

/-- **Simply Connected Mod-2 Homology Sphere Endpoint (`n ≥ 2`)**:
covers simply connected closed smooth `n`-manifolds with `H_*(M; 𝔽₂) ≅ H_*(S^n; 𝔽₂)`
(allowing odd torsion in intermediate integral homology). -/
theorem infinitelyManyPrimeClosedGeodesics_mod2HomologySphere_refGated
    (n : ℕ) (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [instC : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [instM : IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric (𝓡 n) M)
    (hhom : ∀ k : ℕ,
      Nonempty
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
            (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M) ≅
         ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
            (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (SphereSpace n)))) :
    HasInfinitelyManyPrimeClosedGeodesicImages (𝓡 n) g :=
  @infinitelyManyPrimeClosedGeodesics_of_targetHypothesis_refGated
    M _ _ _ _ _ (CrossModel.sphere n hn) instC instM g
    (TargetManifoldHypothesis.ofMod2HomologySphere hn hhom)

end HomotopyCrossReferenceGate

#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCROSS_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopySphere_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_standardSphere_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyComplexProj_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyQuaternionicProj_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_homotopyCayleyPlane_refGated
#print axioms HomotopyCrossReferenceGate.infinitelyManyPrimeClosedGeodesics_mod2HomologySphere_refGated
