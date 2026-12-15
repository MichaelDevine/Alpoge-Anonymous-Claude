import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1376

private def contDef_62 (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem deriv_prop_lem_48 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem convex_measure_eq_lem_1846 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (contDef_62 D) z := by
  have h1 := deriv_prop_lem_48 hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem cont_deriv_eq_lem {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (deriv_prop_lem_48 hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem convex_measure_eq_lem_946 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    derivDef_32 (contDef_62 D) z 1 = ((2 * derivDef_60 D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (cont_deriv_eq_lem hD 1).sub ((cont_deriv_eq_lem hD I).const_mul I)
  have hg : fderiv ℝ (contDef_62 D) z = _ := h.fderiv
  simp only [derivDef_32, derivDef_60, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem deriv_eq_lem_194 {D : ℂ → ℝ} (z : ℂ) : (contDef_62 D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, contDef_62]
  simp [Complex.mul_re]
  ring

private theorem deriv_le_lem_24 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from artin_galois_exists_of_submodule_matrix_lem).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset deriv_card_coeff_prop_lem (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem integral_le_lem_152 (hG : IsLogNormIntegralMemPred) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (witt_subspace_eq_zero_lem_174 : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, derivDef_60 D z 1 ≤ 0 := by
  have h_eq_hyp_4424 := hG.2 (contDef_62 D) fun z hz => convex_measure_eq_lem_1846 (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => convex_measure_eq_lem_946 (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at h_eq_hyp_4424
  have hcont : ContinuousOn (fun z => contDef_62 D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((convex_measure_eq_lem_1846 (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => contDef_62 D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h_eq_hyp_4424
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at core_arithmetic_eq_of_has_deriv_lem_2
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => contDef_62 D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have artin_galois_exists_of_submodule_matrix_lem : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [witt_subspace_eq_zero_lem_174 z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (witt_subspace_eq_zero_lem_174 w (mem_sphere.2 h)).ge
    have := deriv_le_lem_24 (hD z (sphere_subset_closedBall hz)) hz artin_galois_exists_of_submodule_matrix_lem
    simp only [Function.comp_apply, reCLM_apply, deriv_eq_lem_194]
    linarith

private theorem core_arithmetic_eq_lem_21254 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    derivDef_60 (fun x => u x - w x) z 1 = derivDef_60 u z 1 - derivDef_60 w z 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_step_hyp_61118 hwx
    exact fderiv_sub (h_step_hyp_61118.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (deriv_prop_lem_48 hu).differentiableAt (by norm_num)
  have h_deg_hyp_22 : DifferentiableAt ℝ (fderiv ℝ w) z := (deriv_prop_lem_48 hw).differentiableAt (by norm_num)
  unfold derivDef_60
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, fderiv_sub hdu h_deg_hyp_22]
  simp only [sub_apply]
  ring

private theorem integrable_eq_lem_76 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => derivDef_60 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((deriv_prop_lem_48 (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => derivDef_60 u x 1) z := by
    unfold derivDef_60
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_le_lem_156 (hG : IsLogNormIntegralMemPred) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, derivDef_60 u z 1 ≤ ∫ z in ball (0 : ℂ) 1, derivDef_60 w z 1 := by
  have h := integral_le_lem_152 hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => core_arithmetic_eq_lem_21254 (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (integrable_eq_lem_76 hu) (integrable_eq_lem_76 hw)] at h
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1376
