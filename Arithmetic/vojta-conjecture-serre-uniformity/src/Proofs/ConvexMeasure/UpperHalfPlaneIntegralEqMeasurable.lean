module
public import Proofs.ComplexAnalytic.UpperHalfPlaneComplexAnalyticEq

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory

private lemma integral_eq_of_measurable_lem_14 {S : Set ℍ} (hS : MeasurableSet S)
    (f : ℍ → ENNReal) :
    ∫⁻ ζ in S, f ζ =
      ∫⁻ x in (↑) '' S, ENNReal.ofReal (1 / x.im ^ 2) * f (ofComplex x) := by
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have hd : Measurable fun ζ : ℍ ↦
      ((((1 : NNReal) / NNReal.mk ζ.im ζ.im_pos.le) ^ 2 : NNReal) : ENNReal) := by
    refine Measurable.coe_nnreal_ennreal (Continuous.measurable ?_)
    refine .pow (.div₀ continuous_const ?_ ?_) _
    · exact continuous_im.subtype_mk _
    · exact fun x ↦ NNReal.ne_iff.mp x.im_ne_zero
  rw [volume_def, restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top),
    ← Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
    ← Measure.restrict_restrict', ← mp.setLIntegral_comp_emb measurableEmbedding_coe]
  · refine setLIntegral_congr_fun hS fun ζ _ ↦ ?_
    simp only [Pi.mul_apply, ofComplex_apply]
    congr 1
    rw [ENNReal.ofReal, ← Real.toNNReal_coe (r := (1 / NNReal.mk ζ.im ζ.im_pos.le) ^ 2)]
    congr 2
    simp
  · exact measurableEmbedding_coe.measurableSet_range

private lemma has_deriv_prop_lem_18 (z : ℍ) {w : ℂ} (hw : w ≠ 1) :
    HasDerivAt (coreArithmeticDef_750 z) ((z.im : ℂ) * (Complex.I * 2 / (1 - w) ^ 2)) w := by
  have hw' : 1 - w ≠ 0 := sub_ne_zero.2 hw.symm
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * (1 + w)) Complex.I w := by
    simpa using ((hasDerivAt_id w).const_add 1).const_mul Complex.I
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub 1
  have h4 := ((h1.div h2 hw').const_mul (z.im : ℂ)).const_add (z.re : ℂ)
  convert h4 using 1
  · funext x
    simp [coreArithmeticDef_750]
  · field_simp
    ring

private lemma cont_det_norm_eq_lem_2 (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

theorem norm_integral_eq_lem_10 (z : ℍ) (ρ : ℝ) (U : ℍ → ENNReal) :
    ∫⁻ ζ in Metric.ball z ρ, U ζ =
      ∫⁻ w in Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)),
        ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) * U (ofComplex (coreArithmeticDef_750 z w)) := by
  have hB : Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (Real.tanh_lt_one _).le
  have hnorm : ∀ w ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)), ‖w‖ < 1 := fun w hw ↦ by
    simpa using hB hw
  have coeff_ne_zero_of_val_lem : ∀ w ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)), w ≠ 1 := fun w hw h ↦ by
    simpa [h] using hnorm w hw
  rw [integral_eq_of_measurable_lem_14 Metric.isOpen_ball.measurableSet,
    ← complex_analytic_eq_lem_638 z ρ,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Metric.isOpen_ball.measurableSet
      (fun w hw ↦
          ((has_deriv_prop_lem_18 z (coeff_ne_zero_of_val_lem w hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      ((complex_analytic_ne_zero_lem_64 z).mono hB)]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
  have h1 : ‖w‖ < 1 := hnorm w hw
  have hy : 0 < z.im := z.im_pos
  have h_norm_lt_hyp_72 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (coeff_ne_zero_of_val_lem w hw).symm)
  have core_arithmetic_exists_lem_718 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), cont_det_norm_eq_lem_2,
    norm_eq_lem_264 z h1]
  congr 2
  rw [abs_of_nonneg (by positivity)]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
    abs_of_pos hy, Complex.norm_ofNat, Complex.norm_I]
  field_simp
  ring

end UpperHalfPlane
