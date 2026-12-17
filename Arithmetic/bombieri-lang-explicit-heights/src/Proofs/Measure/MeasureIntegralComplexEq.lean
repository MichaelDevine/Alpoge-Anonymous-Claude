import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3546.MeasureIntegralNs43

open aux_sym_5167.AuxNs5459

theorem complex_norm_eq_lem_46 (z : ℂ) : aux_sym_3547 (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold aux_sym_3547
  have hc : (2 • ⇑(innerSL ℝ (E := ℂ)) : ℂ → ℂ →L[ℝ] ℝ) = ⇑(2 • innerSL ℝ (E := ℂ)) := by
    ext
    simp
  rw [fderiv_norm_sq, hc, ContinuousLinearMap.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_one, Complex.norm_I]
  norm_num

theorem eq_of_complex_lem_726 {f q : ℂ → ℝ} {z : ℂ} (M : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (hq : ContDiffAt ℝ 2 q z) (v : ℂ) :
    aux_sym_3547 (fun w => f w - M * q w) z v = aux_sym_3547 f z v - M * aux_sym_3547 q z v := by
  have h1 : fderiv ℝ (fun w => f w - M * q w) =ᶠ[𝓝 z] fun w => fderiv ℝ f w - M • fderiv ℝ q w := by
    filter_upwards [hf.eventually (by simp), hq.eventually (by simp)] with w hfw hqw
    have aux_sym_7270 : DifferentiableAt ℝ f w := hfw.differentiableAt (by simp)
    have h_step_49406 : DifferentiableAt ℝ q w := hqw.differentiableAt (by simp)
    rw [fderiv_fun_sub aux_sym_7270 (h_step_49406.const_mul M), fderiv_const_mul h_step_49406]
  have h_step_36738 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h_step_49433 : DifferentiableAt ℝ (fderiv ℝ q) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold aux_sym_3547
  have hsub : HasFDerivAt (fun w => fderiv ℝ f w - M • fderiv ℝ q w)
      (fderiv ℝ (fderiv ℝ f) z - M • fderiv ℝ (fderiv ℝ q) z) z :=
    h_step_36738.hasFDerivAt.sub (h_step_49433.hasFDerivAt.const_smul M)
  rw [h1.fderiv_eq, hsub.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem le_of_complex_dist_lem_3 (hG : integralComplexDistDef) (f : ℂ → ℝ) (M : ℝ)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 f z) (hle : ∀ z ∈ ball (0 : ℂ) 1, aux_sym_3547 f z 1 ≤ M) :
    Real.circleAverage f 0 1 - f 0 ≤ M := by
  have hq : ContDiff ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have aux_sym_8786 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w => f w - M * ‖w‖ ^ 2) z :=
    fun z hz => (hf z hz).sub (contDiffAt_const.mul hq.contDiffAt)
  have aux_sym_4939 := hG.1 (fun w => f w - M * ‖w‖ ^ 2) aux_sym_8786
  have hint : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      aux_sym_3547 (fun w => f w - M * ‖w‖ ^ 2) z 1 ≤ 0 := by
    apply setIntegral_nonpos measurableSet_ball
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [eq_of_complex_lem_726 M (hf z (ball_subset_closedBall hz)) hq.contDiffAt, complex_norm_eq_lem_46]
    have h1 : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) :=
      mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz'.le))
    have h2 : aux_sym_3547 f z 1 - M * 1 ≤ 0 := by linarith [hle z hz]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hfc : CircleIntegrable f 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    exact (hf z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hqc : CircleIntegrable (fun w : ℂ => M * ‖w‖ ^ 2) 0 1 :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.circleIntegrable zero_le_one
  have hav : Real.circleAverage (fun w => f w - M * ‖w‖ ^ 2) 0 1 = Real.circleAverage f 0 1 - M := by
    rw [Real.circleAverage_fun_sub hfc hqc]
    congr 1
    apply Real.circleAverage_const_on_circle
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simp [hx1]
  rw [hav] at aux_sym_4939
  simp only [norm_zero] at aux_sym_4939
  linarith

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3546.MeasureIntegralNs43
