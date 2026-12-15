module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart10
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def IsAbelianHeightsLtPred20 (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma abelian_heights_prop_lem_236 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma abelian_heights_eq_lem_1878 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (polynomialRingsDef_410 a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = polynomialRingsDef_410 a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, polynomialRingsDef_410]
  have h1 : UpperHalfPlane.ofComplex (polynomialRingsDef_410 a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma abelian_heights_ne_zero_lem_350 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma matrix_linear_eq_lem_10486 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma deriv_ne_zero_lem_20 {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply abelian_heights_ne_zero_lem_350 z
  rw [hz', h4, h]
  ring

private lemma deriv_ne_zero_lem_38 {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have core_arithmetic_eq_lem_23628 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply abelian_heights_ne_zero_lem_350 z
  rw [hz', core_arithmetic_eq_lem_23628, h]
  ring

private lemma abelian_heights_eventually_of_deriv_lem {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma abelian_heights_eventually_of_deriv_lem_2 {h_lt_hyp_1158 h_step_hyp_8276 : ℕ} (F : ModularForm 𝒮ℒ h_lt_hyp_1158) (G : ModularForm 𝒮ℒ h_step_hyp_8276)
    (h_step_hyp_11646 : h_lt_hyp_1158 ≠ 0) {τ₀ : ℂ} (h_step_hyp_15398 : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (val_fld_2938 : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ h_lt_hyp_1158 * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ h_lt_hyp_1158 ∧
      μ t ^ h_step_hyp_8276 * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ h_step_hyp_8276 * t := by
  have hFa := abelian_heights_prop_lem_236 F h_step_hyp_15398
  have h_le_hyp_4510 := abelian_heights_prop_lem_236 G h_step_hyp_15398
  obtain ⟨n, hn, hnk⟩ := matrix_linear_eq_lem_10486 hFa hF h_step_hyp_11646
  have core_arithmetic_le_lem_1142 : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow h_step_hyp_11646])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ h_step_hyp_8276 with h_step_hyp_44526
  have hga : AnalyticAt ℂ g τ₀ := h_le_hyp_4510.div (hn.pow h_step_hyp_8276) (pow_ne_zero _ core_arithmetic_le_lem_1142)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ h_step_hyp_8276 -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ h_step_hyp_8276) τ₀) / (n τ₀ ^ h_step_hyp_8276) ^ 2) τ₀ :=
      h_le_hyp_4510.differentiableAt.hasDerivAt.div (hn.pow h_step_hyp_8276).differentiableAt.hasDerivAt
        (pow_ne_zero _ core_arithmetic_le_lem_1142)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero val_fld_2938 (pow_ne_zero _ core_arithmetic_le_lem_1142)) (pow_ne_zero _ (pow_ne_zero _ core_arithmetic_le_lem_1142))
  obtain ⟨τ, h_step_hyp_2296, h_le_hyp_8702, h_le_hyp_15172⟩ := abelian_heights_eventually_of_deriv_lem hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), h_step_hyp_2296,
    analyticAt_const.div (hn.comp_of_eq h_step_hyp_2296 h_le_hyp_8702) (by simpa [h_le_hyp_8702] using core_arithmetic_le_lem_1142), h_le_hyp_8702, ?_⟩
  have h_eq_hyp_2388 : ContinuousAt τ 0 := h_step_hyp_2296.continuousAt
  have core_arithmetic_eq_of_has_deriv_lem : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp h_eq_hyp_2388
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [h_le_hyp_8702]; exact h_step_hyp_15398))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq h_eq_hyp_2388 h_le_hyp_8702).eventually_ne (by simpa [h_le_hyp_8702] using core_arithmetic_le_lem_1142)
  filter_upwards [core_arithmetic_eq_of_has_deriv_lem, hnt, h_le_hyp_15172] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ h_step_hyp_8276 ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma abelian_heights_eq_lem_1922 (t : ℂ) :
    (abelianHeightsDef_358 1728 t).c₄ = 1296 ∧ (abelianHeightsDef_358 1728 t).c₆ = 46656 * t ∧
      (abelianHeightsDef_358 0 t).c₄ = 1296 * t ∧ (abelianHeightsDef_358 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [abelianHeightsDef_358, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem abelian_heights_eventually_lem_12 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = IsAbelianHeightsLtPred20 j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ IsAbelianHeightsNeZeroPred52 (abelianHeightsDef_358 j₀ t).c₄ (abelianHeightsDef_358 j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with h_step_hyp_18288
    have h_step_hyp_28436 : IsPrimitiveRoot ρ 3 := by
      simpa [h_step_hyp_18288] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := h_step_hyp_28436.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have h_le_hyp_9498 : ρ ^ 3 = 1 := h_step_hyp_28436.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [h_step_hyp_18288, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have h_le_hyp_10326 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : polynomialRingsDef_410 0 (-1) 1 1 ρ = ρ := by
      rw [polynomialRingsDef_410, div_eq_iff (by push_cast; simpa using h_le_hyp_10326)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := h_step_hyp_28436.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := abelian_heights_eq_lem_1878 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * h_le_hyp_9498
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have core_arithmetic_eq_lem_23628 : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro core_arithmetic_eq_lem_23628
      apply abelian_heights_ne_zero_lem_350 ρ
      rw [h4, core_arithmetic_eq_lem_23628]
      ring
    obtain ⟨τ, μ, h_step_hyp_2296, h_step_hyp_23764, h_le_hyp_8702, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := abelian_heights_eventually_of_deriv_lem_2 ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm core_arithmetic_eq_lem_23628 h4 (deriv_ne_zero_lem_38 hIm h4)
    refine ⟨τ, μ, h_step_hyp_2296, h_step_hyp_23764, by rw [h_le_hyp_8702, IsAbelianHeightsLtPred20]; simp [h_step_hyp_18288], ?_⟩
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with t ⟨ht, hμ, h_val_lt_hyp_18, h_step_hyp_27308⟩
    obtain ⟨-, -, h_eq_hyp_1426, h_step_hyp_53056⟩ := abelian_heights_eq_lem_1922 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [h_eq_hyp_1426, h_step_hyp_27308]; norm_num
    · rw [h_step_hyp_53056, h_val_lt_hyp_18]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : polynomialRingsDef_410 0 (-1) 1 0 I = I := by simp [polynomialRingsDef_410, Complex.div_I]
    have core_arithmetic_eq_lem_23628 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := abelian_heights_eq_lem_1878 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have h_step_hyp_25396 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [h_step_hyp_25396] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply abelian_heights_ne_zero_lem_350 I
      rw [h4, core_arithmetic_eq_lem_23628]
      ring
    obtain ⟨τ, μ, h_step_hyp_2296, h_step_hyp_23764, h_le_hyp_8702, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := abelian_heights_eventually_of_deriv_lem_2 ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 core_arithmetic_eq_lem_23628 (deriv_ne_zero_lem_20 hIm core_arithmetic_eq_lem_23628)
    refine ⟨τ, μ, h_step_hyp_2296, h_step_hyp_23764, by rw [h_le_hyp_8702, IsAbelianHeightsLtPred20]; simp, ?_⟩
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with t ⟨ht, hμ, h_step_hyp_27308, h_val_lt_hyp_18⟩
    obtain ⟨h_eq_hyp_1426, h_step_hyp_53056, -, -⟩ := abelian_heights_eq_lem_1922 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [h_eq_hyp_1426, h_step_hyp_27308]; norm_num
    · rw [h_step_hyp_53056, h_val_lt_hyp_18]; norm_num

end Corollaries
