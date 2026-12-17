import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6734.MeasurableMeasureNs5

open aux_sym_5167.AuxNs5459

variable {n : ℕ}

private def linearMapComplexDef_16 (n : ℕ) (ζ : ℂ) : AuxStruct22 n →ₗ[ℝ] AuxStruct22 n :=
  ((ζ • LinearMap.id : AuxStruct22 n →ₗ[ℂ] AuxStruct22 n)).restrictScalars ℝ

private lemma eq_of_complex_lem_289 (ζ : ℂ) (x : AuxStruct22 n) : linearMapComplexDef_16 n ζ x = ζ • x := rfl

private lemma det_linear_map_eq_lem_6 (ζ : ℂ) : LinearMap.det (linearMapComplexDef_16 n ζ) = Complex.normSq ζ ^ n := by
  rw [linearMapComplexDef_16, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma integral_dist_le_of_measurable_lem_2 {F : AuxStruct22 n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y ≤ ∫⁻ x in ball (0 : AuxStruct22 n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have aux_sym_6395 : LinearMap.det (linearMapComplexDef_16 n ζ) ≠ 0 := by
    rw [det_linear_map_eq_lem_6]; positivity
  have aux_sym_5060 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (AuxStruct22 n)) aux_sym_6395
  have hmeas : Measurable (linearMapComplexDef_16 n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (linearMapComplexDef_16 n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : AuxStruct22 n) 1).indicator F (linearMapComplexDef_16 n ζ x) =
      ENNReal.ofReal |(LinearMap.det (linearMapComplexDef_16 n ζ))⁻¹| * ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, aux_sym_5060, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [det_linear_map_eq_lem_6] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have aux_sym_6653 : 0 < d := by positivity
  have aux_sym_1538 : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have aux_sym_5952 : ∫⁻ x, (ball (0 : AuxStruct22 n) 1).indicator F (linearMapComplexDef_16 n ζ x) ≤
      ∫⁻ x in ball (0 : AuxStruct22 n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : AuxStruct22 n) 1
    · have hx2 : x ∈ ball (0 : AuxStruct22 n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [eq_of_complex_lem_289, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [eq_of_complex_lem_289, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr aux_sym_6653)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul aux_sym_6653.le, mul_inv_cancel₀ aux_sym_6653.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : AuxStruct22 n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr aux_sym_1538
    _ = _ := one_mul _

theorem measurable_integral_le_lem (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : AuxStruct22 n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : AuxStruct22 n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have h_step_42651 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have h_step_5902 : MeasurableSet A := h_step_42651.measurableSet
  have h_step_20999 : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have h_step_37854 : volume A ≠ 0 := by
    refine h_step_42651.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have h_step_3440 : volume A ≠ ⊤ :=
    ((measure_mono h_step_20999).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : AuxStruct22 n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne h_step_37854).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : AuxStruct22 n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : AuxStruct22 n) 1, F y) * volume A ≤ volume (ball (0 : AuxStruct22 n) 2) * B := by
    calc (∫⁻ y in ball (0 : AuxStruct22 n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : AuxStruct22 n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : AuxStruct22 n) 2, F (ζ • x) := by
          refine setLIntegral_mono' h_step_5902 fun ζ hζ => integral_dist_le_of_measurable_lem_2 hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : AuxStruct22 n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : AuxStruct22 n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set h_step_20999).trans (hB x hx)
      _ = volume (ball (0 : AuxStruct22 n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl h_step_37854) (Or.inl h_step_3440)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6734.MeasurableMeasureNs5
