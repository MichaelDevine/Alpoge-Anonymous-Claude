import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs35

open aux_sym_5167.AuxNs5459

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma eq_of_complex_lem_239 (f : ℂ → ℂ) (z : ℂ) : aux_sym_1609 f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [aux_sym_1609]

private lemma aux_eq_lem_15258 (f : ℂ → ℂ) (z : ℂ) : aux_sym_310 f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [aux_sym_310]

private lemma eq_of_complex_deriv_lem_8 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : aux_sym_1609 f z 1 = (L 1 + I * L I) / 2 := by
  rw [eq_of_complex_lem_239, h.fderiv]

private lemma eq_of_complex_deriv_lem {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : aux_sym_310 f z 1 = (L 1 - I * L I) / 2 := by
  rw [aux_eq_lem_15258, h.fderiv]

private lemma eq_of_deriv_lem_3 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    aux_sym_1609 (fun t => f t * g t) z 1 = aux_sym_1609 f z 1 * g z + f z * aux_sym_1609 g z 1 := by
  rw [eq_of_complex_deriv_lem_8 (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), eq_of_complex_lem_239, eq_of_complex_lem_239]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma eq_of_deriv_lem_4 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    aux_sym_1609 (fun t => f t - g t) z 1 = aux_sym_1609 f z 1 - aux_sym_1609 g z 1 := by
  rw [eq_of_complex_deriv_lem_8 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), eq_of_complex_lem_239, eq_of_complex_lem_239]
  simp only [sub_apply]
  ring

private lemma eq_of_deriv_lem_2 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    aux_sym_310 (fun t => f t - g t) z 1 = aux_sym_310 f z 1 - aux_sym_310 g z 1 := by
  rw [eq_of_complex_deriv_lem (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), aux_eq_lem_15258, aux_eq_lem_15258]
  simp only [sub_apply]
  ring

private lemma eq_of_complex_lem_1113 (f : ℂ → ℂ) (z : ℂ) : aux_sym_1609 (fun t => star (f t)) z 1 = star (aux_sym_310 f z 1) := by
  simp only [eq_of_complex_lem_239, aux_eq_lem_15258, fderiv_star]
  simp

private lemma eq_of_complex_lem_94 (f : ℂ → ℂ) (z : ℂ) : aux_sym_310 (fun t => star (f t)) z 1 = star (aux_sym_1609 f z 1) := by
  simp only [eq_of_complex_lem_239, aux_eq_lem_15258, fderiv_star]
  simp
  ring

private lemma deriv_eq_of_complex_lem_28 (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma eq_of_complex_lem_781 (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma eq_zero_of_complex_deriv_lem_19 (h : DifferentiableAt ℂ f z) : aux_sym_1609 f z 1 = 0 := by
  rw [eq_of_complex_lem_239, deriv_eq_of_complex_lem_28 h, deriv_eq_of_complex_lem_28 h, eq_of_complex_lem_781]
  ring

private lemma deriv_eq_of_complex_lem_27 (h : DifferentiableAt ℂ f z) : aux_sym_310 f z 1 = deriv f z := by
  rw [aux_eq_lem_15258, deriv_eq_of_complex_lem_28 h, deriv_eq_of_complex_lem_28 h, eq_of_complex_lem_781]
  ring

private lemma aux_lem_15433 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => aux_sym_1609 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [aux_sym_1609]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma aux_lem_15472 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => aux_sym_310 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [aux_sym_310]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma continuous_lem_215 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => aux_sym_1609 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [aux_sym_1609]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma continuous_lem_82 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => aux_sym_310 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [aux_sym_310]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma aux_lem_7265 {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma aux_eq_lem_8839 (h : ContDiffAt ℝ 2 f z) :
    aux_sym_1609 (fun t => aux_sym_310 f t 1) z 1 = aux_sym_310 (fun t => aux_sym_1609 f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => aux_sym_310 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [aux_eq_lem_15258]; ring
  have e2 : (fun t => aux_sym_1609 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [eq_of_complex_lem_239]; ring
  rw [e1, e2, eq_of_complex_deriv_lem_8 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    eq_of_complex_deriv_lem (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma eq_zero_of_complex_lem_49 {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrable_dist_of_complex_lem_2 {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma norm_le_of_complex_lem_74 (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem integral_complex_le_lem_5 (hG : integralComplexDistDef) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (h_step_50056 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖aux_sym_1609 P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, h_step_43943⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      aux_sym_310 w t 1 * star (w t) - w t * star (aux_sym_1609 w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have aux_sym_2090 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have aux_sym_5848 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (aux_sym_2090 z hz)).sub (aux_lem_7265 (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have aux_sym_5488 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have aux_sym_4939 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := aux_lem_15472 (aux_sym_5848 z hz)
    have h2 := aux_lem_15433 (aux_sym_5848 z hz)
    have h3 : ContDiffAt ℝ 1 w z := (aux_sym_5848 z hz).of_le (by norm_num)
    rw [h_step_43943]
    exact ((h1.mul (aux_lem_7265 h3)).sub (h3.mul (aux_lem_7265 h2))).sub (h3.mul (aux_sym_5488 z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2 ≤ ‖aux_sym_1609 P z 1‖ ^ 2 + (aux_sym_1609 G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have aux_sym_2935 : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have aux_sym_572 : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have aux_sym_3338 : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have h_step_7085 : DifferentiableAt ℝ a z := aux_sym_572.restrictScalars ℝ
    have h_step_48004 : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (aux_lem_7265 (hb2 z hz)).differentiableAt (by norm_num)
    have aux_sym_1254 : DifferentiableAt ℝ w z := (aux_sym_5848 z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => aux_sym_310 w t 1) z :=
      (aux_lem_15472 (aux_sym_5848 z hz)).differentiableAt (by norm_num)
    have h_step_17784 : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (aux_lem_7265 (aux_sym_5848 z hz)).differentiableAt (by norm_num)
    have h_step_46962 : DifferentiableAt ℝ (fun t => star (aux_sym_1609 w t 1)) z :=
      (aux_lem_7265 (aux_lem_15433 (aux_sym_5848 z hz))).differentiableAt (by norm_num)
    have h_step_6459 : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have h_step_26264 : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := h_step_6459.restrictScalars ℝ
    have h_step_41011 : aux_sym_310 w z 1 = aux_sym_310 P z 1 - deriv a z := by
      rw [hw, eq_of_deriv_lem_2 (f := fun t => P t - a t) (g := fun t => star (b t)) (aux_sym_2935.sub h_step_7085) h_step_48004,
        eq_of_deriv_lem_2 aux_sym_2935 h_step_7085, deriv_eq_of_complex_lem_27 aux_sym_572, eq_of_complex_lem_94, eq_zero_of_complex_deriv_lem_19 aux_sym_3338, star_zero, sub_zero]
    have h_step_29462 : aux_sym_1609 w z 1 = aux_sym_1609 P z 1 - star (deriv b z) := by
      rw [hw, eq_of_deriv_lem_4 (f := fun t => P t - a t) (g := fun t => star (b t)) (aux_sym_2935.sub h_step_7085) h_step_48004,
        eq_of_deriv_lem_4 aux_sym_2935 h_step_7085, eq_zero_of_complex_deriv_lem_19 aux_sym_572, eq_of_complex_lem_1113, deriv_eq_of_complex_lem_27 aux_sym_3338, sub_zero]
    have h_step_21523 : aux_sym_1609 G z 1 = (aux_sym_1609 (fun t => aux_sym_310 w t 1) z 1 * star (w z) + aux_sym_310 w z 1 * star (aux_sym_310 w z 1)) -
        (aux_sym_1609 w z 1 * star (aux_sym_1609 w z 1) + w z * star (aux_sym_310 (fun t => aux_sym_1609 w t 1) z 1)) -
        aux_sym_1609 w z 1 * (2 * deriv b z) := by
      rw [h_step_43943, eq_of_deriv_lem_4 (f := fun t => aux_sym_310 w t 1 * star (w t) - w t * star (aux_sym_1609 w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul h_step_17784).sub (aux_sym_1254.mul h_step_46962)) (aux_sym_1254.mul h_step_26264),
        eq_of_deriv_lem_4 (f := fun t => aux_sym_310 w t 1 * star (w t)) (g := fun t => w t * star (aux_sym_1609 w t 1))
          (D1.mul h_step_17784) (aux_sym_1254.mul h_step_46962),
        eq_of_deriv_lem_3 D1 h_step_17784, eq_of_deriv_lem_3 aux_sym_1254 h_step_46962, eq_of_deriv_lem_3 aux_sym_1254 h_step_26264, eq_of_complex_lem_1113, eq_of_complex_lem_1113, eq_zero_of_complex_deriv_lem_19 h_step_6459]
      ring
    rw [aux_eq_lem_8839 (aux_sym_5848 z hz)] at h_step_21523
    have hP' : aux_sym_1609 P z 1 = aux_sym_1609 w z 1 + star (deriv b z) := by rw [h_step_29462]; ring
    rw [h_step_21523, ← h_step_41011, hP']
    exact norm_le_of_complex_lem_74 _ _ _ _ _
  have h_step_53232 : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [h_step_50056 z hz]
  have h_step_7283 : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    eq_zero_of_complex_lem_49 fun z hz => by rw [h_step_43943]; simp [h_step_53232 z hz]
  have aux_sym_7635 : IntegrableOn (fun z => ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrable_dist_of_complex_lem_2 fun z hz =>
    ((continuous_lem_82 ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have aux_sym_4725 : IntegrableOn (fun z => ‖aux_sym_1609 P z 1‖ ^ 2) (ball 0 1) := integrable_dist_of_complex_lem_2 fun z hz =>
    (continuous_lem_215 ((hP z hz).of_le (by norm_num))).norm.pow 2
  have aux_sym_5959 : IntegrableOn (fun z => aux_sym_1609 G z 1) (ball 0 1) := integrable_dist_of_complex_lem_2 fun z hz =>
    continuous_lem_215 (aux_sym_4939 z hz)
  have aux_sym_6145 : IntegrableOn (fun z => (aux_sym_1609 G z 1).re) (ball 0 1) := integrable_dist_of_complex_lem_2 fun z hz =>
    Complex.continuous_re.continuousAt.comp (continuous_lem_215 (aux_sym_4939 z hz))
  have aux_sym_8919 := integral_re (𝕜 := ℂ) aux_sym_5959
  simp only [RCLike.re_to_complex] at aux_sym_8919
  calc ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖aux_sym_1609 P z 1‖ ^ 2 + (aux_sym_1609 G z 1).re) :=
        setIntegral_mono_on aux_sym_7635 (aux_sym_4725.add aux_sym_6145) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖aux_sym_1609 P z 1‖ ^ 2 := by
        rw [integral_add aux_sym_4725 aux_sym_6145, aux_sym_8919, hG.2 G aux_sym_4939, h_step_7283]
        simp

end aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs35
