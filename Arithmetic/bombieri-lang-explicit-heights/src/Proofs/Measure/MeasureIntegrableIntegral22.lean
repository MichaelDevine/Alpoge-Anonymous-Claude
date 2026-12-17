import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs32

private def complexDef_606 (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem deriv_of_complex_lem_39 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem of_complex_lem_201 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (complexDef_606 D) z := by
  have h1 := deriv_of_complex_lem_39 hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem complex_deriv_lem {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (deriv_of_complex_lem_39 hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem complex_eq_lem_101 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    aux_sym_1609 (complexDef_606 D) z 1 = ((2 * aux_sym_3547 D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (complex_deriv_lem hD 1).sub ((complex_deriv_lem hD I).const_mul I)
  have hg : fderiv ℝ (complexDef_606 D) z = _ := h.fderiv
  simp only [aux_sym_1609, aux_sym_3547, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem deriv_eq_of_complex_lem_7 {D : ℂ → ℝ} (z : ℂ) : (complexDef_606 D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, complexDef_606]
  simp [Complex.mul_re]
  ring

private theorem deriv_le_of_complex_dist_lem_2 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (aux_sym_2099 : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from aux_sym_2099).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset aux_sym_1439 (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem integral_complex_le_lem_14 (hG : integralComplexDistDef) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (aux_sym_6647 : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, aux_sym_3547 D z 1 ≤ 0 := by
  have h_step_25293 := hG.2 (complexDef_606 D) fun z hz => of_complex_lem_201 (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => complex_eq_lem_101 (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at h_step_25293
  have hcont : ContinuousOn (fun z => complexDef_606 D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((of_complex_lem_201 (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => complexDef_606 D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have aux_sym_8919 := congrArg Complex.re h_step_25293
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at aux_sym_8919
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => complexDef_606 D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have aux_sym_2099 : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [aux_sym_6647 z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (aux_sym_6647 w (mem_sphere.2 h)).ge
    have := deriv_le_of_complex_dist_lem_2 (hD z (sphere_subset_closedBall hz)) hz aux_sym_2099
    simp only [Function.comp_apply, reCLM_apply, deriv_eq_of_complex_lem_7]
    linarith

private theorem aux_eq_lem_13675 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    aux_sym_3547 (fun x => u x - w x) z 1 = aux_sym_3547 u z 1 - aux_sym_3547 w z 1 := by
  have aux_sym_398 : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_step_54074 hwx
    exact fderiv_sub (h_step_54074.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (deriv_of_complex_lem_39 hu).differentiableAt (by norm_num)
  have h_step_54001 : DifferentiableAt ℝ (fderiv ℝ w) z := (deriv_of_complex_lem_39 hw).differentiableAt (by norm_num)
  unfold aux_sym_3547
  rw [aux_sym_398.fderiv_eq, fderiv_sub hdu h_step_54001]
  simp only [sub_apply]
  ring

private theorem integrable_complex_lem_7 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => aux_sym_3547 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((deriv_of_complex_lem_39 (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => aux_sym_3547 u x 1) z := by
    unfold aux_sym_3547
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_complex_le_lem_16 (hG : integralComplexDistDef) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, aux_sym_3547 u z 1 ≤ ∫ z in ball (0 : ℂ) 1, aux_sym_3547 w z 1 := by
  have h := integral_complex_le_lem_14 hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => aux_eq_lem_13675 (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (integrable_complex_lem_7 hu) (integrable_complex_lem_7 hw)] at h
  linarith

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs32
