import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1976DerivLe2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ComplexAnalyticNs146

private lemma norm_le_lem_182 {N : ℕ} (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma complex_analytic_eq_lem_518 {N : ℕ} {φ : ℂ → Space2 N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => matrixNormSumDef (φ y)) x := by
  unfold matrixNormSumDef
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have core_arithmetic_eq_of_has_deriv_lem_2 : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have core_arithmetic_eq_of_has_deriv_lem : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (core_arithmetic_eq_of_has_deriv_lem_2.mul core_arithmetic_eq_of_has_deriv_lem_2).add (core_arithmetic_eq_of_has_deriv_lem.mul core_arithmetic_eq_of_has_deriv_lem)

private lemma cont_eq_lem_50 {N : ℕ} : ContDiff ℝ 2 (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma tensor_liouville_lt_lem_26 {N : ℕ} {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact core_arithmetic_eq_lem_15176 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold matrixNormSumDef
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma core_arithmetic_eq_lem_21254 {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : derivDef_60 (f₁ - f₂) z v = derivDef_60 f₁ z v - derivDef_60 f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [derivDef_60, this]
  simp
  ring

private lemma norm_eq_lem_16 (hL : IsMatrixExistsPred148) (c d : ℝ) (z : ℂ) :
    derivDef_60 ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 polynomial_rings_eq_of_mvpoly_poly_lem_560 hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (matrixNormSumDef : Space2 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [matrixNormSumDef]
  have hl : derivDef_60 (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (Space2 1) matrixNormSumDef _ z 1 (cont_eq_lem_50.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [matrixNormSumDef]
  rw [hd, hl]
  simp

theorem diff_on_diff_exp_eq_zero_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (h_finrank_le_hyp_28 : IsAnalyticExistsPred2) {N : ℕ}
    {S : Set (Space2 N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → Space2 N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h_step_hyp_2866 : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (h_step_hyp_43902 : ∀ z ∈ ball (0 : ℂ) R, matrixNormDef (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ matrixNormSumDef (exp (h z) • g z) ∧ matrixNormSumDef (exp (h z) • g z) ≤ N := by
  have polynomial_rings_eq_lem_148 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ h_step_hyp_2866 z hz)
  have h_lt_hyp_1018 : ∀ z ∈ ball (0 : ℂ) R, 0 < matrixNormSumDef (g z) := fun z hz => tensor_liouville_lt_lem_26 (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (matrixNormSumDef (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with h_step_hyp_3754
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (matrixNormSumDef (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (h_lt_hyp_1018 _ (hmem ζ hζ))).comp
        (f := fun ζ => matrixNormSumDef (g ((r : ℂ) * ζ))) (complex_analytic_eq_lem_518 h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := h_finrank_le_hyp_28 f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (matrixNormSumDef (g z)) := by
    intro z hz
    have matrix_linear_eq_lem_13028 : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ matrix_linear_eq_lem_13028)
    have h_ne_zero_hyp_1034 : (r : ℂ) * (z / r) = z := by field_simp
    simp only [h_step_hyp_3754, h_ne_zero_hyp_1034, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → Space2 N := fun z => exp (h z) • g z with h_step_hyp_34592
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (polynomial_rings_eq_lem_148 hz))
  have h_eq_hyp_7670 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have h_diff_on_diff_hyp_4 : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (h_eq_hyp_7670 z (ball_subset_closedBall hz)).differentiableWithinAt
  have h_step_hyp_20914 : ∀ z, matrixNormSumDef (G z) = Real.exp (2 * (h z).re) * matrixNormSumDef (g z) := by
    intro z
    rw [h_step_hyp_34592, norm_le_lem_182, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have h_lt_hyp_2122 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < matrixNormSumDef (G z) := fun z hz => by
    rw [h_step_hyp_20914]; exact mul_pos (Real.exp_pos _) (h_lt_hyp_1018 z (polynomial_rings_eq_lem_148 hz))
  have h_step_hyp_52550 : ∀ z ∈ sphere (0 : ℂ) r, matrixNormSumDef (G z) = 1 := by
    intro z hz
    have hp := h_lt_hyp_1018 z (polynomial_rings_eq_lem_148 (sphere_subset_closedBall hz))
    rw [h_step_hyp_20914, core_arithmetic_eq_of_has_deriv_lem_2 z hz, show 2 * (-(1 / 2) * Real.log (matrixNormSumDef (g z))) = -Real.log (matrixNormSumDef (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have h_step_hyp_46074 : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (h_eq_hyp_7670 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ matrixNormSumDef (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [h_step_hyp_52550 w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (matrixNormSumDef (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with h_step_hyp_56988
  have h_step_hyp_7254 : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have h_eq_hyp_6100 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (matrixNormSumDef (G z))) z := by
    intro z hz
    have h_cont_hyp_150 : ContDiffAt ℝ 2 G z :=
      ((h_diff_on_diff_hyp_4.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (cont_eq_lem_50.contDiffAt.comp z h_cont_hyp_150).log (h_lt_hyp_2122 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (h_eq_hyp_6100 z hz).sub (h_step_hyp_7254 z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, derivDef_60 v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_nonempty_hyp_28 : G z ≠ 0 := fun h0 => by simpa [h0, matrixNormSumDef] using h_lt_hyp_2122 z hz'
    rw [h_step_hyp_56988, core_arithmetic_eq_lem_21254 (h_eq_hyp_6100 z hz) (h_step_hyp_7254 z), norm_eq_lem_16 hL]
    have norm_le_lem_26 : ContDiffAt ℝ 2 (fun w : Space2 N => Real.log (matrixNormSumDef w)) (G z) :=
      cont_eq_lem_50.contDiffAt.log (h_lt_hyp_2122 z hz').ne'
    have h_mem_hyp_530 : AnalyticAt ℂ G z := h_diff_on_diff_hyp_4.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (Space2 N) (fun w : Space2 N => Real.log (matrixNormSumDef w)) G z 1 norm_le_lem_26 h_mem_hyp_530
    have e2 := (((hG N 0).2 (G z) h_nonempty_hyp_28).2 (fderiv ℂ G z 1)).1
    have diff_deriv_eq_lem_12 : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have matrix_linear_eq_lem_9940 : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      diff_deriv_eq_lem_12.deriv
    have matrix_linear_eq_lem_662 := (((hG N 0).2 (g z) (hg0 z (polynomial_rings_eq_lem_148 hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have matrix_linear_eq_lem_8308 : derivDef_60 (fun z => Real.log (matrixNormSumDef (G z))) z 1 = matrixNormDef (g z) (deriv g z) := by
      change derivDef_60 ((fun w : Space2 N => Real.log (matrixNormSumDef w)) ∘ G) z 1 = _
      rw [e1, e2, matrix_linear_eq_lem_9940]; exact matrix_linear_eq_lem_662
    rw [matrix_linear_eq_lem_8308]
    linarith [h_step_hyp_43902 z (polynomial_rings_eq_lem_148 hz')]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [h_step_hyp_56988, h_step_hyp_52550 z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have h_cont_hyp_150 : ContinuousOn G (closedBall 0 r) := fun z hz => (h_eq_hyp_7670 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((cont_eq_lem_50.continuous.comp_continuousOn h_cont_hyp_150)).log (fun z hz => (h_lt_hyp_2122 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have artin_galois_exists_of_submodule_matrix_lem := ConvexMeasureNs1976.convex_measure_le_of_cont_lem_6 hvc hcont hneg supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := artin_galois_exists_of_submodule_matrix_lem z hz'
    simp only [h_step_hyp_56988, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (matrixNormSumDef (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (matrixNormSumDef (G z))) := Real.exp_le_exp.2 hle
      _ = matrixNormSumDef (G z) := Real.exp_log (h_lt_hyp_2122 z hz')
  · change matrixNormSumDef (G z) ≤ N
    unfold matrixNormSumDef
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (h_step_hyp_46074 i z hz)
      _ = N := by simp

end Arithmetic2.Hyperbolic.ComplexAnalyticNs146
