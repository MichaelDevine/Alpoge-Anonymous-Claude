import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureComplexDerivLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureComplexNs12

private lemma aux_eq_lem_2454 {N : ℕ} (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma analytic_of_complex_lem_6 {N : ℕ} {φ : ℂ → AuxStruct22 N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => aux_sym_1914 (φ y)) x := by
  unfold aux_sym_1914
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have aux_sym_8919 : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have aux_sym_6739 : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (aux_sym_8919.mul aux_sym_8919).add (aux_sym_6739.mul aux_sym_6739)

private lemma aux_lem_2878 {N : ℕ} : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma aux_lt_lem_788 {N : ℕ} {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact aux_sym_6589 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold aux_sym_1914
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma aux_eq_lem_13675 {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : aux_sym_3547 (f₁ - f₂) z v = aux_sym_3547 f₁ z v - aux_sym_3547 f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [aux_sym_3547, this]
  simp
  ring

private lemma complex_norm_eq_lem_2 (hL : matrixComplexAnalyticDef_2) (c d : ℝ) (z : ℂ) :
    aux_sym_3547 ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have aux_sym_4595 : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 aux_sym_4595 hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (aux_sym_1914 : AuxStruct22 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [aux_sym_1914]
  have hl : aux_sym_3547 (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (AuxStruct22 1) aux_sym_1914 _ z 1 (aux_lem_2878.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [aux_sym_1914]
  rw [hd, hl]
  simp

theorem complex_deriv_eq_zero_lem_6 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (h_step_8232 : complexDistDef_6) {N : ℕ}
    {S : Set (AuxStruct22 N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → AuxStruct22 N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h_step_2469 : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (h_step_38784 : ∀ z ∈ ball (0 : ℂ) R, aux_decl_566 (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ aux_sym_1914 (exp (h z) • g z) ∧ aux_sym_1914 (exp (h z) • g z) ≤ N := by
  have aux_sym_446 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ h_step_2469 z hz)
  have h_step_25605 : ∀ z ∈ ball (0 : ℂ) R, 0 < aux_sym_1914 (g z) := fun z hz => aux_lt_lem_788 (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (aux_sym_1914 (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with h_step_3303
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (aux_sym_1914 (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (h_step_25605 _ (hmem ζ hζ))).comp
        (f := fun ζ => aux_sym_1914 (g ((r : ℂ) * ζ))) (analytic_of_complex_lem_6 h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := h_step_8232 f hfA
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
  have aux_sym_8919 : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (aux_sym_1914 (g z)) := by
    intro z hz
    have aux_sym_10234 : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ aux_sym_10234)
    have h_step_28515 : (r : ℂ) * (z / r) = z := by field_simp
    simp only [h_step_3303, h_step_28515, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → AuxStruct22 N := fun z => exp (h z) • g z with h_step_30488
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (aux_sym_446 hz))
  have h_step_43943 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have h_step_6661 : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (h_step_43943 z (ball_subset_closedBall hz)).differentiableWithinAt
  have h_step_18503 : ∀ z, aux_sym_1914 (G z) = Real.exp (2 * (h z).re) * aux_sym_1914 (g z) := by
    intro z
    rw [h_step_30488, aux_eq_lem_2454, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have h_step_51548 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < aux_sym_1914 (G z) := fun z hz => by
    rw [h_step_18503]; exact mul_pos (Real.exp_pos _) (h_step_25605 z (aux_sym_446 hz))
  have h_step_46513 : ∀ z ∈ sphere (0 : ℂ) r, aux_sym_1914 (G z) = 1 := by
    intro z hz
    have hp := h_step_25605 z (aux_sym_446 (sphere_subset_closedBall hz))
    rw [h_step_18503, aux_sym_8919 z hz, show 2 * (-(1 / 2) * Real.log (aux_sym_1914 (g z))) = -Real.log (aux_sym_1914 (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have h_step_40667 : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (h_step_43943 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ aux_sym_1914 (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [h_step_46513 w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (aux_sym_1914 (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with h_step_50439
  have h_step_6366 : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have h_step_35130 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (aux_sym_1914 (G z))) z := by
    intro z hz
    have h_step_32086 : ContDiffAt ℝ 2 G z :=
      ((h_step_6661.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (aux_lem_2878.contDiffAt.comp z h_step_32086).log (h_step_51548 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (h_step_35130 z hz).sub (h_step_6366 z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, aux_sym_3547 v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_step_42222 : G z ≠ 0 := fun h0 => by simpa [h0, aux_sym_1914] using h_step_51548 z hz'
    rw [h_step_50439, aux_eq_lem_13675 (h_step_35130 z hz) (h_step_6366 z), complex_norm_eq_lem_2 hL]
    have aux_sym_514 : ContDiffAt ℝ 2 (fun w : AuxStruct22 N => Real.log (aux_sym_1914 w)) (G z) :=
      aux_lem_2878.contDiffAt.log (h_step_51548 z hz').ne'
    have h_step_6545 : AnalyticAt ℂ G z := h_step_6661.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (AuxStruct22 N) (fun w : AuxStruct22 N => Real.log (aux_sym_1914 w)) G z 1 aux_sym_514 h_step_6545
    have e2 := (((hG N 0).2 (G z) h_step_42222).2 (fderiv ℂ G z 1)).1
    have aux_sym_2511 : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have aux_sym_7858 : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      aux_sym_2511.deriv
    have aux_sym_755 := (((hG N 0).2 (g z) (hg0 z (aux_sym_446 hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have aux_sym_6595 : aux_sym_3547 (fun z => Real.log (aux_sym_1914 (G z))) z 1 = aux_decl_566 (g z) (deriv g z) := by
      change aux_sym_3547 ((fun w : AuxStruct22 N => Real.log (aux_sym_1914 w)) ∘ G) z 1 = _
      rw [e1, e2, aux_sym_7858]; exact aux_sym_755
    rw [aux_sym_6595]
    linarith [h_step_38784 z (aux_sym_446 hz')]
  have aux_sym_7917 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [h_step_50439, h_step_46513 z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have h_step_32086 : ContinuousOn G (closedBall 0 r) := fun z hz => (h_step_43943 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((aux_lem_2878.continuous.comp_continuousOn h_step_32086)).log (fun z hz => (h_step_51548 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have aux_sym_2099 := MeasureComplexNs13.complex_dist_le_of_continuous_lem_2 hvc hcont hneg aux_sym_7917
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := aux_sym_2099 z hz'
    simp only [h_step_50439, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (aux_sym_1914 (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (aux_sym_1914 (G z))) := Real.exp_le_exp.2 hle
      _ = aux_sym_1914 (G z) := Real.exp_log (h_step_51548 z hz')
  · change aux_sym_1914 (G z) ≤ N
    unfold aux_sym_1914
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (h_step_40667 i z hz)
      _ = N := by simp

end aux_sym_5167.AuxNs5459.MeasureComplexNs12
