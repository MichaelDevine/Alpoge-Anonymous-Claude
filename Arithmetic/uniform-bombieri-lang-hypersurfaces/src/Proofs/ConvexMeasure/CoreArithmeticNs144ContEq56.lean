import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1558

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

theorem cont_eq_lem_56 {m : ℕ} : Continuous fun z : Space2 m => matrixNormSumDef z := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem cont_prop_of_measurable_lem {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : CoreArithmeticNs1474 Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + matrixNormSumDef (C.p x))
  refine Continuous.log (continuous_const.add (cont_eq_lem_56.comp hp)) fun x => ?_
  have : 0 ≤ matrixNormSumDef (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem exp_le_lem_170 {m : ℕ} (a : Space2 (m + 1)) (B N Ω : Set (Space2 (m + 1)))
    (hK : IsCompact (closure B)) (h_subset_hyp_226 : closure B ⊆ Ω) (hN : IsOpen N)
    (witt_subspace_eq_zero_lem_174 : ∀ z ∈ Ω, coeffAbsSumDef a z = 0 → z ∈ N) (hcont : Continuous (coeffAbsSumDef a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖coeffAbsSumDef a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra h_le_hyp_13008
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, h_le_hyp_13008⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, h_step_hyp_21172, artin_galois_exists_of_submodule_matrix_lem⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖coeffAbsSumDef a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact h_step_hyp_21172.2 (witt_subspace_eq_zero_lem_174 z0 (h_subset_hyp_226 h_step_hyp_21172.1) h0)
    refine ⟨min ‖coeffAbsSumDef a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra h_le_hyp_13008
    have hm : ‖coeffAbsSumDef a z0‖ ≤ ‖coeffAbsSumDef a z‖ :=
      isMinOn_iff.mp artin_galois_exists_of_submodule_matrix_lem z ⟨subset_closure hz.1, h_le_hyp_13008⟩
    have hlt : ‖coeffAbsSumDef a z‖ < ‖coeffAbsSumDef a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem convex_measure_le_lem_3700 (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2880 := by
  intro matrix_linear_eq_lem_7804 primePrimeDef_28 _ combinatorics_graph_exists_lem_10 h_step_hyp_15868
  obtain ⟨c, hc⟩ := h_step_hyp_15868
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc h_subset_hyp_226 hφ hf hM
  have mvpoly_poly_eventually_lem_40 : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ (n + 1) Y C hC
  have h_subset_hyp_154 : B ⊆ C.base := subset_closure.trans h_subset_hyp_226
  have hφc : ContinuousOn φ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (mvpoly_poly_eventually_lem_40.smooth ℝ φ hφ.1).1
  have h_step_hyp_23174 : ContinuousOn (φ + C.α) C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    hφc.add (cont_prop_of_measurable_lem C hC.cont).continuousOn
  obtain ⟨N, g, h_step_hyp_12358, h_val_hyp_274, h_step_hyp_25430, hg, hgf, h_norm_hyp_158⟩ := combinatorics_graph_exists_lem_10 n Y C a (φ + C.α) f hC h_step_hyp_23174 hf
  have hell : Continuous (coeffAbsSumDef a) :=
    continuous_iff_continuousAt.2 fun z => ((primePrimeDef_28 n a).1 z).1.continuousAt
  obtain ⟨ε, hε, prop_fld_734, h_le_hyp_9800⟩ := exp_le_lem_170 a B N C.base hBc h_subset_hyp_226 h_step_hyp_12358 h_step_hyp_25430 hell
  set S := B ∩ {z | ‖coeffAbsSumDef a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have h_subset_hyp_100 : S ⊆ C.base := h_le_hyp_9800.trans h_val_hyp_274
  have hCB : (C.core_arithmetic_prop_of_inj_lem B).CoreArithmeticNs3170 := mvpoly_poly_eventually_lem_40.restrict B hB.1 h_subset_hyp_154
  have hCS : (C.core_arithmetic_prop_of_inj_lem S).CoreArithmeticNs3170 := mvpoly_poly_eventually_lem_40.restrict S hSo h_subset_hyp_100
  have h_det_le_hyp : (C.core_arithmetic_prop_of_inj_lem N).CoreArithmeticNs3170 := mvpoly_poly_eventually_lem_40.restrict N h_step_hyp_12358 h_val_hyp_274
  have h_eq_hyp_1692 : (C.core_arithmetic_prop_of_inj_lem N).ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ (n + 1) Y (C.core_arithmetic_prop_of_inj_lem N) h_det_le_hyp
  have h_eq_hyp_848 : (C.core_arithmetic_prop_of_inj_lem S).ContCompactStruct := matrix_linear_eq_lem_7804.mass (n + 1) Y (C.core_arithmetic_prop_of_inj_lem S) hCS
  have matrix_linear_mem_lem_2216 : ContinuousOn g (C.core_arithmetic_prop_of_inj_lem N).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    (h_eq_hyp_1692.smooth ℂ g (h_eq_hyp_1692.artin_galois_prop_lem_1672 g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.core_arithmetic_prop_of_inj_lem S).matrix_linear_prop_of_mvpoly_poly_lem_2 := by
    have hsub : (C.core_arithmetic_prop_of_inj_lem S).matrix_linear_prop_of_mvpoly_poly_lem_2 ⊆ (C.core_arithmetic_prop_of_inj_lem N).matrix_linear_prop_of_mvpoly_poly_lem_2 := fun x hx => h_le_hyp_9800 hx
    have h_step_hyp_7400 : (C.core_arithmetic_prop_of_inj_lem S).matrix_linear_prop_of_mvpoly_poly_lem_2 ⊆ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := fun x hx => h_subset_hyp_100 hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((matrix_linear_mem_lem_2216.mono hsub).norm.pow 2).mul (h_step_hyp_23174.mono h_step_hyp_7400).neg.rexp)
  have h_sum_hyp_258 : ∫⁻ x in (C.core_arithmetic_prop_of_inj_lem B).p ⁻¹' ((C.core_arithmetic_prop_of_inj_lem B).base ∩ {z | ‖coeffAbsSumDef a z‖ < ε}),
      wt g (φ + (C.core_arithmetic_prop_of_inj_lem B).α) x ∂(C.core_arithmetic_prop_of_inj_lem B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have h_step_hyp_57186 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.core_arithmetic_prop_of_inj_lem B).μ).restrict
        ((C.core_arithmetic_prop_of_inj_lem B).p ⁻¹' ((C.core_arithmetic_prop_of_inj_lem B).base ∩ {z | ‖coeffAbsSumDef a z‖ < ε})) =
          (C.core_arithmetic_prop_of_inj_lem S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict h_step_hyp_57186, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (h_eq_hyp_848.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.core_arithmetic_prop_of_inj_lem S).base, ∑' x : (C.core_arithmetic_prop_of_inj_lem S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => h_norm_hyp_158 ξ (h_le_hyp_9800 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖coeffAbsSumDef a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, wt f (φ + C.α) x :=
          (primePrimeDef_28 n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.sumIntegralDef_6 a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (convex_measure_le_lem_3700 ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have h_step_hyp_34598 : (C.core_arithmetic_prop_of_inj_lem B).AnalyticLogStruct φ :=
    ⟨fun x hx => hφ.1 x (h_subset_hyp_154 hx), fun x hx v => hφ.2 x (h_subset_hyp_154 hx) v⟩
  have h_step_hyp_2866 : ((C.core_arithmetic_prop_of_inj_lem B).core_arithmetic_prop_of_inj_lem ((C.core_arithmetic_prop_of_inj_lem B).base ∩ {z | ‖coeffAbsSumDef a z‖ < ε})).ComplexAnalyticNs154 g :=
    fun x hx => hg x (h_le_hyp_9800 hx)
  obtain ⟨F, hF, hFg, h_step_hyp_23314⟩ :=
    hc n Y (C.core_arithmetic_prop_of_inj_lem B) a φ g ε (10 * M) hCB hB h_step_hyp_34598 hε prop_fld_734 h_step_hyp_2866 h_sum_hyp_258
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (h_subset_hyp_154 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.core_arithmetic_prop_of_inj_lem B).α) x ∂(C.core_arithmetic_prop_of_inj_lem B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + matrixNormSumDef a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := h_step_hyp_23314
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + matrixNormSumDef a) * M := by push_cast; ring

end ConvexMeasureNs1558

theorem ConvexMeasureNs1558 : IsCoreArithmeticEqPred2880 := by
  exact _root_.Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs1558.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
