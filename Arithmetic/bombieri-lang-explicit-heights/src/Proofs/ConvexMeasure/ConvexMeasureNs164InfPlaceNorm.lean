import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs2176.ConvexMeasureNs164

open Arithmetic2.Hyperbolic

variable {n : ℕ}

private def IsInfPlaceNormInfPlaceLePred (n : ℕ) (ζ : ℂ) : Space2 n →ₗ[ℝ] Space2 n :=
  ((ζ • LinearMap.id : Space2 n →ₗ[ℂ] Space2 n)).restrictScalars ℝ

private lemma det_eq_lem_112 (ζ : ℂ) (x : Space2 n) : IsInfPlaceNormInfPlaceLePred n ζ x = ζ • x := rfl

private lemma measurable_det_norm_le_lem (ζ : ℂ) : LinearMap.det (IsInfPlaceNormInfPlaceLePred n ζ) = Complex.normSq ζ ^ n := by
  rw [IsInfPlaceNormInfPlaceLePred, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma integral_le_of_measurable_norm_lem_2 {F : Space2 n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : Space2 n) 1, F y ≤ ∫⁻ x in ball (0 : Space2 n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (IsInfPlaceNormInfPlaceLePred n ζ) ≠ 0 := by
    rw [measurable_det_norm_le_lem]; positivity
  have mvpoly_poly_coeff_eq_lem_106 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space2 n)) diff_det_eq_of_matrix_lem_6
  have hmeas : Measurable (IsInfPlaceNormInfPlaceLePred n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (IsInfPlaceNormInfPlaceLePred n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : Space2 n) 1).indicator F (IsInfPlaceNormInfPlaceLePred n ζ x) =
      ENNReal.ofReal |(LinearMap.det (IsInfPlaceNormInfPlaceLePred n ζ))⁻¹| * ∫⁻ y in ball (0 : Space2 n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, mvpoly_poly_coeff_eq_lem_106, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [measurable_det_norm_le_lem] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have core_arithmetic_exists_lem_828 : 0 < d := by positivity
  have core_arithmetic_eq_lem_3242 : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have matrix_eq_zero_lem_168 : ∫⁻ x, (ball (0 : Space2 n) 1).indicator F (IsInfPlaceNormInfPlaceLePred n ζ x) ≤
      ∫⁻ x in ball (0 : Space2 n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : Space2 n) 1
    · have hx2 : x ∈ ball (0 : Space2 n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [det_eq_lem_112, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [det_eq_lem_112, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr core_arithmetic_exists_lem_828)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : Space2 n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : Space2 n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul core_arithmetic_exists_lem_828.le, mul_inv_cancel₀ core_arithmetic_exists_lem_828.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : Space2 n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr core_arithmetic_eq_lem_3242
    _ = _ := one_mul _

theorem measurable_integral_ne_lem (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Space2 n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : Space2 n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : Space2 n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have h_step_hyp_48210 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have h_measurable_hyp_14 : MeasurableSet A := h_step_hyp_48210.measurableSet
  have h_subset_hyp_110 : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have h_ne_zero_hyp_1368 : volume A ≠ 0 := by
    refine h_step_hyp_48210.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have h_ne_hyp_24 : volume A ≠ ⊤ :=
    ((measure_mono h_subset_hyp_110).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : Space2 n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne h_ne_zero_hyp_1368).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : Space2 n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : Space2 n) 1, F y) * volume A ≤ volume (ball (0 : Space2 n) 2) * B := by
    calc (∫⁻ y in ball (0 : Space2 n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : Space2 n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : Space2 n) 2, F (ζ • x) := by
          refine setLIntegral_mono' h_measurable_hyp_14 fun ζ hζ => integral_le_of_measurable_norm_lem_2 hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : Space2 n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : Space2 n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set h_subset_hyp_110).trans (hB x hx)
      _ = volume (ball (0 : Space2 n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl h_ne_zero_hyp_1368) (Or.inl h_ne_hyp_24)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs2176.ConvexMeasureNs164
