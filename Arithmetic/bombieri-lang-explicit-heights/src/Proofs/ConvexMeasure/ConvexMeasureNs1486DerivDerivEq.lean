import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1486

open Arithmetic2.Hyperbolic

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma has_deriv_deriv_eq_lem_6 (f : ℂ → ℂ) (z : ℂ) : derivDef_32 f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [derivDef_32]

private lemma deriv_eq_lem_816 (f : ℂ → ℂ) (z : ℂ) : derivDef_8 f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [derivDef_8]

private lemma deriv_eq_lem_228 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : derivDef_32 f z 1 = (L 1 + I * L I) / 2 := by
  rw [has_deriv_deriv_eq_lem_6, h.fderiv]

private lemma diff_deriv_eq_lem_6 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : derivDef_8 f z 1 = (L 1 - I * L I) / 2 := by
  rw [deriv_eq_lem_816, h.fderiv]

private lemma convex_measure_eq_of_diff_lem_24 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivDef_32 (fun t => f t * g t) z 1 = derivDef_32 f z 1 * g z + f z * derivDef_32 g z 1 := by
  rw [deriv_eq_lem_228 (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), has_deriv_deriv_eq_lem_6, has_deriv_deriv_eq_lem_6]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma convex_measure_eq_of_diff_lem_32 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivDef_32 (fun t => f t - g t) z 1 = derivDef_32 f z 1 - derivDef_32 g z 1 := by
  rw [deriv_eq_lem_228 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), has_deriv_deriv_eq_lem_6, has_deriv_deriv_eq_lem_6]
  simp only [sub_apply]
  ring

private lemma convex_measure_eq_of_diff_lem_10 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivDef_8 (fun t => f t - g t) z 1 = derivDef_8 f z 1 - derivDef_8 g z 1 := by
  rw [diff_deriv_eq_lem_6 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), deriv_eq_lem_816, deriv_eq_lem_816]
  simp only [sub_apply]
  ring

private lemma deriv_eq_lem_874 (f : ℂ → ℂ) (z : ℂ) : derivDef_32 (fun t => star (f t)) z 1 = star (derivDef_8 f z 1) := by
  simp only [has_deriv_deriv_eq_lem_6, deriv_eq_lem_816, fderiv_star]
  simp

private lemma diff_deriv_eq_lem_4 (f : ℂ → ℂ) (z : ℂ) : derivDef_8 (fun t => star (f t)) z 1 = star (derivDef_32 f z 1) := by
  simp only [has_deriv_deriv_eq_lem_6, deriv_eq_lem_816, fderiv_star]
  simp
  ring

private lemma deriv_eq_of_diff_lem_90 (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma diff_eq_zero_lem_4 (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma diff_deriv_eq_zero_lem_4 (h : DifferentiableAt ℂ f z) : derivDef_32 f z 1 = 0 := by
  rw [has_deriv_deriv_eq_lem_6, deriv_eq_of_diff_lem_90 h, deriv_eq_of_diff_lem_90 h, diff_eq_zero_lem_4]
  ring

private lemma deriv_eq_of_diff_lem_88 (h : DifferentiableAt ℂ f z) : derivDef_8 f z 1 = deriv f z := by
  rw [deriv_eq_lem_816, deriv_eq_of_diff_lem_90 h, deriv_eq_of_diff_lem_90 h, diff_eq_zero_lem_4]
  ring

private lemma deriv_eq_lem_430 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => derivDef_32 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [derivDef_32]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma deriv_eq_lem_432 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => derivDef_8 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [derivDef_8]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma cont_deriv_eq_lem_20 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => derivDef_32 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [derivDef_32]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma cont_deriv_eq_lem_12 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => derivDef_8 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [derivDef_8]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma convex_measure_eq_lem_1744 {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma core_arithmetic_eq_lem_13746 (h : ContDiffAt ℝ 2 f z) :
    derivDef_32 (fun t => derivDef_8 f t 1) z 1 = derivDef_8 (fun t => derivDef_32 f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => derivDef_8 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [deriv_eq_lem_816]; ring
  have e2 : (fun t => derivDef_32 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [has_deriv_deriv_eq_lem_6]; ring
  rw [e1, e2, deriv_eq_lem_228 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    diff_deriv_eq_lem_6 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma convex_measure_eq_zero_lem_390 {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrable_prop_of_cont_lem_8 {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma norm_le_lem_448 (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem deriv_norm_le_of_analytic_lem (hG : IsLogNormIntegralMemPred) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (h_eq_hyp_8766 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖derivDef_32 P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, h_eq_hyp_7670⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      derivDef_8 w t 1 * star (w t) - w t * star (derivDef_32 w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have matrix_linear_eq_lem_2406 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have core_arithmetic_exists_lem_718 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (matrix_linear_eq_lem_2406 z hz)).sub (convex_measure_eq_lem_1744 (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have has_deriv_eq_lem_62 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have val_fld_2938 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := deriv_eq_lem_432 (core_arithmetic_exists_lem_718 z hz)
    have h2 := deriv_eq_lem_430 (core_arithmetic_exists_lem_718 z hz)
    have h3 : ContDiffAt ℝ 1 w z := (core_arithmetic_exists_lem_718 z hz).of_le (by norm_num)
    rw [h_eq_hyp_7670]
    exact ((h1.mul (convex_measure_eq_lem_1744 h3)).sub (h3.mul (convex_measure_eq_lem_1744 h2))).sub (h3.mul (has_deriv_eq_lem_62 z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖derivDef_8 P z 1 - deriv a z‖ ^ 2 ≤ ‖derivDef_32 P z 1‖ ^ 2 + (derivDef_32 G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have coeffDef_30 : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have artin_galois_eq_lem_276 : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have cont_sum_eq_lem_2 : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have h_diff_hyp_16 : DifferentiableAt ℝ a z := artin_galois_eq_lem_276.restrictScalars ℝ
    have h_diff_hyp_94 : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (convex_measure_eq_lem_1744 (hb2 z hz)).differentiableAt (by norm_num)
    have abs_lt_lem_58 : DifferentiableAt ℝ w z := (core_arithmetic_exists_lem_718 z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => derivDef_8 w t 1) z :=
      (deriv_eq_lem_432 (core_arithmetic_exists_lem_718 z hz)).differentiableAt (by norm_num)
    have h_diff_hyp_36 : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (convex_measure_eq_lem_1744 (core_arithmetic_exists_lem_718 z hz)).differentiableAt (by norm_num)
    have h_diff_hyp_90 : DifferentiableAt ℝ (fun t => star (derivDef_32 w t 1)) z :=
      (convex_measure_eq_lem_1744 (deriv_eq_lem_430 (core_arithmetic_exists_lem_718 z hz))).differentiableAt (by norm_num)
    have h_diff_hyp_12 : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have h_diff_hyp_48 : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := h_diff_hyp_12.restrictScalars ℝ
    have h_step_hyp_46432 : derivDef_8 w z 1 = derivDef_8 P z 1 - deriv a z := by
      rw [hw, convex_measure_eq_of_diff_lem_10 (f := fun t => P t - a t) (g := fun t => star (b t)) (coeffDef_30.sub h_diff_hyp_16) h_diff_hyp_94,
        convex_measure_eq_of_diff_lem_10 coeffDef_30 h_diff_hyp_16, deriv_eq_of_diff_lem_88 artin_galois_eq_lem_276, diff_deriv_eq_lem_4, diff_deriv_eq_zero_lem_4 cont_sum_eq_lem_2, star_zero, sub_zero]
    have h_step_hyp_33462 : derivDef_32 w z 1 = derivDef_32 P z 1 - star (deriv b z) := by
      rw [hw, convex_measure_eq_of_diff_lem_32 (f := fun t => P t - a t) (g := fun t => star (b t)) (coeffDef_30.sub h_diff_hyp_16) h_diff_hyp_94,
        convex_measure_eq_of_diff_lem_32 coeffDef_30 h_diff_hyp_16, diff_deriv_eq_zero_lem_4 artin_galois_eq_lem_276, deriv_eq_lem_874, deriv_eq_of_diff_lem_88 cont_sum_eq_lem_2, sub_zero]
    have h_le_hyp_6002 : derivDef_32 G z 1 = (derivDef_32 (fun t => derivDef_8 w t 1) z 1 * star (w z) + derivDef_8 w z 1 * star (derivDef_8 w z 1)) -
        (derivDef_32 w z 1 * star (derivDef_32 w z 1) + w z * star (derivDef_8 (fun t => derivDef_32 w t 1) z 1)) -
        derivDef_32 w z 1 * (2 * deriv b z) := by
      rw [h_eq_hyp_7670, convex_measure_eq_of_diff_lem_32 (f := fun t => derivDef_8 w t 1 * star (w t) - w t * star (derivDef_32 w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul h_diff_hyp_36).sub (abs_lt_lem_58.mul h_diff_hyp_90)) (abs_lt_lem_58.mul h_diff_hyp_48),
        convex_measure_eq_of_diff_lem_32 (f := fun t => derivDef_8 w t 1 * star (w t)) (g := fun t => w t * star (derivDef_32 w t 1))
          (D1.mul h_diff_hyp_36) (abs_lt_lem_58.mul h_diff_hyp_90),
        convex_measure_eq_of_diff_lem_24 D1 h_diff_hyp_36, convex_measure_eq_of_diff_lem_24 abs_lt_lem_58 h_diff_hyp_90, convex_measure_eq_of_diff_lem_24 abs_lt_lem_58 h_diff_hyp_48, deriv_eq_lem_874, deriv_eq_lem_874, diff_deriv_eq_zero_lem_4 h_diff_hyp_12]
      ring
    rw [core_arithmetic_eq_lem_13746 (core_arithmetic_exists_lem_718 z hz)] at h_le_hyp_6002
    have hP' : derivDef_32 P z 1 = derivDef_32 w z 1 + star (deriv b z) := by rw [h_step_hyp_33462]; ring
    rw [h_le_hyp_6002, ← h_step_hyp_46432, hP']
    exact norm_le_lem_448 _ _ _ _ _
  have h_step_hyp_60128 : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [h_eq_hyp_8766 z hz]
  have h_sum_hyp_46 : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    convex_measure_eq_zero_lem_390 fun z hz => by rw [h_eq_hyp_7670]; simp [h_step_hyp_60128 z hz]
  have core_arithmetic_le_lem_4728 : IntegrableOn (fun z => ‖derivDef_8 P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrable_prop_of_cont_lem_8 fun z hz =>
    ((cont_deriv_eq_lem_12 ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have core_arithmetic_le_lem_2850 : IntegrableOn (fun z => ‖derivDef_32 P z 1‖ ^ 2) (ball 0 1) := integrable_prop_of_cont_lem_8 fun z hz =>
    (cont_deriv_eq_lem_20 ((hP z hz).of_le (by norm_num))).norm.pow 2
  have core_arithmetic_le_lem_3670 : IntegrableOn (fun z => derivDef_32 G z 1) (ball 0 1) := integrable_prop_of_cont_lem_8 fun z hz =>
    cont_deriv_eq_lem_20 (val_fld_2938 z hz)
  have core_arithmetic_le_lem_3792 : IntegrableOn (fun z => (derivDef_32 G z 1).re) (ball 0 1) := integrable_prop_of_cont_lem_8 fun z hz =>
    Complex.continuous_re.continuousAt.comp (cont_deriv_eq_lem_20 (val_fld_2938 z hz))
  have core_arithmetic_eq_of_has_deriv_lem_2 := integral_re (𝕜 := ℂ) core_arithmetic_le_lem_3670
  simp only [RCLike.re_to_complex] at core_arithmetic_eq_of_has_deriv_lem_2
  calc ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖derivDef_32 P z 1‖ ^ 2 + (derivDef_32 G z 1).re) :=
        setIntegral_mono_on core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850.add core_arithmetic_le_lem_3792) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖derivDef_32 P z 1‖ ^ 2 := by
        rw [integral_add core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3792, core_arithmetic_eq_of_has_deriv_lem_2, hG.2 G val_fld_2938, h_sum_hyp_46]
        simp

end Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1486
