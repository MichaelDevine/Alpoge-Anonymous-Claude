module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.CoreArithmetic.CorollariesDerivEventually12
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def zetaLseriesDef_2 (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma complex_analytic_eq_lem_280 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma matrix_linear_eq_lem_2730 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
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

private lemma matrix_linear_ne_zero_lem_448 (z : ℂ) : zetaLseriesDef_2 z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [zetaLseriesDef_2] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma matrix_linear_lt_lem_116 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ zetaLseriesDef_2 z :=
  ((complex_analytic_eq_lem_280 ModularForm.E₄ hz).pow 3).sub
    ((complex_analytic_eq_lem_280 ModularForm.E₆ hz).pow 2)

private lemma matrix_linear_eq_lem_4672 {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    zetaLseriesDef_2 (polynomialRingsDef_410 a b c d z) = (c * z + d) ^ 12 * zetaLseriesDef_2 z := by
  simp only [zetaLseriesDef_2]
  rw [matrix_linear_eq_lem_2730 (k := 4) ModularForm.E₄ h hz,
    matrix_linear_eq_lem_2730 (k := 6) ModularForm.E₆ h hz]
  ring

private lemma matrix_linear_eq_lem_10486 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma matrix_linear_eventually_of_cont_lem_4 {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz matrix_linear_eq_lem_13028
  by_contra coeff_ne_zero_of_val_lem
  exact hz ⟨matrix_linear_eq_lem_13028, coeff_ne_zero_of_val_lem⟩

private lemma matrix_linear_prop_lem_122 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (polynomialRingsDef_410 a b c d) τ := by
  unfold polynomialRingsDef_410
  fun_prop (disch := exact h)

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
  apply matrix_linear_ne_zero_lem_448 z
  rw [zetaLseriesDef_2, hz', h4, h]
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
  apply matrix_linear_ne_zero_lem_448 z
  rw [zetaLseriesDef_2, hz', core_arithmetic_eq_lem_23628, h]
  ring

private lemma deriv_eventually_lem_16 {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (polynomial_rings_eq_lem_5740 : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (h_step_hyp_15398 : 0 < τ₀.im)
    (hR : polynomialRingsDef_410 0 (-1) 1 d₀ τ₀ = τ₀) (core_arithmetic_eq_zero_lem_46 : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (polynomialRingsDef_410 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / zetaLseriesDef_2 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    complex_analytic_eq_lem_280 f h_step_hyp_15398
  have hH := matrix_linear_lt_lem_116 h_step_hyp_15398
  obtain ⟨s, hs, hsn⟩ := matrix_linear_eq_lem_10486 (h := fun z ↦ 1728 / zetaLseriesDef_2 z)
    (analyticAt_const.div hH (matrix_linear_ne_zero_lem_448 τ₀))
    (div_ne_zero (by norm_num) (matrix_linear_ne_zero_lem_448 τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (matrix_linear_ne_zero_lem_448 z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : polynomialRingsDef_410 0 (-1) 1 d₀ τ₀ = 0 := by simp [polynomialRingsDef_410, h0]
    rw [hR] at this
    rw [this] at h_step_hyp_15398
    simp at h_step_hyp_15398
  have h_step_hyp_27608 : AnalyticAt ℂ (polynomialRingsDef_410 0 (-1) 1 d₀) τ₀ := matrix_linear_prop_lem_122 (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [core_arithmetic_eq_zero_lem_46], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, core_arithmetic_eq_zero_lem_46, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have h_le_hyp_12520 : ContinuousAt (polynomialRingsDef_410 0 (-1) 1 d₀) τ₀ := h_step_hyp_27608.continuousAt
    have core_arithmetic_eq_of_has_deriv_lem : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_step_hyp_15398
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have coeff_ne_zero_of_val_lem : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (polynomialRingsDef_410 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq h_le_hyp_12520 hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have polynomial_rings_eq_lem_774 : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [core_arithmetic_eq_of_has_deriv_lem, coeff_ne_zero_of_val_lem] with τ hτ h_step_hyp_3828
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, polynomial_rings_eq_lem_5740, matrix_linear_eq_lem_4672 (by norm_num) hτ]
      have h1 := matrix_linear_ne_zero_lem_448 τ
      push_cast
      field_simp
    have polynomial_rings_eq_lem_1442 : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [matrix_linear_eventually_of_cont_lem_4 hqc he polynomial_rings_eq_lem_774, core_arithmetic_eq_of_has_deriv_lem] with τ hq hτ
    rw [polynomial_rings_eq_lem_1442] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [matrix_linear_eq_lem_2730 f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def matrixLinearDef_1166 : ℂ := cexp (2 * Real.pi * I / 3)

private lemma matrix_linear_eq_zero_lem_1606 : IsPrimitiveRoot matrixLinearDef_1166 3 := by
  simpa [matrixLinearDef_1166] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma matrix_linear_eq_zero_lem_196 : matrixLinearDef_1166 ^ 2 + matrixLinearDef_1166 + 1 = 0 := by
  have := matrix_linear_eq_zero_lem_1606.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma matrix_linear_lt_lem_156 : 0 < matrixLinearDef_1166.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [matrixLinearDef_1166, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma deriv_eventually_lem_6 {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ polynomialRingsDef_410 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (polynomialRingsDef_410 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 τ = polynomialRingsDef_838 τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : polynomialRingsDef_410 0 (-1) 1 0 I   = I := by simp [polynomialRingsDef_410, Complex.div_I]
    have core_arithmetic_eq_lem_23628 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := matrix_linear_eq_lem_2730              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have h_step_hyp_25396 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [h_step_hyp_25396] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, h_eq_hyp_9244, h_ne_zero_hyp_298⟩ := deriv_eventually_lem_16 (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR core_arithmetic_eq_lem_23628 (deriv_ne_zero_lem_20 hIm core_arithmetic_eq_lem_23628)
    have matrix_eq_zero_lem_168 : ∀ τ, polynomialRingsDef_838 τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [h_ne_zero_hyp_298 τ, polynomialRingsDef_838]
      have h0 := matrix_linear_ne_zero_lem_448 τ
      simp only [zetaLseriesDef_2] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [h_eq_hyp_9244] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [matrix_eq_zero_lem_168 τ, matrix_eq_zero_lem_168 I, hg0]
      ring
  · set ρ : ℂ := matrixLinearDef_1166 with h_step_hyp_18288
    have h_step_hyp_35584 : τ₀ = ρ := h
    subst h_step_hyp_35584
    have hρ : ρ ^ 2 + ρ + 1 = 0 := matrix_linear_eq_zero_lem_196
    have h_le_hyp_9498 : ρ ^ 3 = 1 := matrix_linear_eq_zero_lem_1606.pow_eq_one
    have hIm : 0 < ρ.im := matrix_linear_lt_lem_156
    have h_le_hyp_10326 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : polynomialRingsDef_410 0 (-1) 1 1 ρ = ρ := by
      rw [polynomialRingsDef_410, div_eq_iff (by push_cast; simpa using h_le_hyp_10326)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * h_le_hyp_9498
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      matrix_linear_eq_zero_lem_1606.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := matrix_linear_eq_lem_2730 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, h_eq_hyp_9244, h_ne_zero_hyp_298⟩ := deriv_eventually_lem_16 (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (deriv_ne_zero_lem_38 hIm h4)
    have matrix_eq_zero_lem_168 : ∀ τ, polynomialRingsDef_838 τ = g τ ^ 3 := by
      intro τ
      rw [h_ne_zero_hyp_298 τ, polynomialRingsDef_838]
      simp only [zetaLseriesDef_2]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [h_eq_hyp_9244] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [matrix_eq_zero_lem_168 τ, matrix_eq_zero_lem_168 ρ, hg0]
      ring

private lemma convex_measure_ne_zero_of_norm_lem {a b c d : ℤ} (diff_det_eq_of_matrix_lem_6 : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_11818 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    polynomialRingsDef_410 a b c d (polynomialRingsDef_410 a' b' c' d' τ) =
      polynomialRingsDef_410 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [polynomialRingsDef_410]
  push_cast
  have e1 : (a : ℂ) * ((a' * τ + b') / (c' * τ + d')) + b =
      ((a * a' + b * c') * τ + (a * b' + b * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : (c : ℂ) * ((a' * τ + b') / (c' * τ + d')) + d =
      ((c * a' + d * c') * τ + (c * b' + d * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

private lemma matrix_linear_eq_zero_lem_418 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : polynomialRingsDef_410 a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [polynomialRingsDef_410, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma matrix_linear_eq_zero_lem_636 {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma matrix_linear_eq_lem_7788 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := matrix_linear_eq_zero_lem_636 (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma matrix_linear_eventually_lem_96 {a b c d d₀ : ℤ} {τ₀ : ℂ} (h_step_hyp_15398 : 0 < τ₀.im)
    (diff_det_eq_of_matrix_lem_6 : 0 < a * d - b * c) (hfix : polynomialRingsDef_410 a b c d τ₀ = τ₀)
    (hR : polynomialRingsDef_410 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_410 0 (-1) 1 d₀ (polynomialRingsDef_410 a b c d τ) =
      polynomialRingsDef_410 a b c d (polynomialRingsDef_410 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := matrix_linear_eq_zero_lem_418 (convex_measure_ne_zero_of_norm_lem diff_det_eq_of_matrix_lem_6 h_step_hyp_15398) hfix
  have e2 := matrix_linear_eq_zero_lem_418 (convex_measure_ne_zero_of_norm_lem hR1 h_step_hyp_15398) hR
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_eq_lem_7788 h_step_hyp_15398.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_step_hyp_15398] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [matrix_linear_eq_lem_11818 (convex_measure_ne_zero_of_norm_lem diff_det_eq_of_matrix_lem_6 hτ'), matrix_linear_eq_lem_11818 (convex_measure_ne_zero_of_norm_lem hR1 hτ')]
  congr 1 <;> first | linear_combination linear_recurrence_eq_lem_486 | linear_combination -linear_recurrence_eq_lem_486 | linear_combination linear_recurrence_eq_lem_320 |
    linear_combination -linear_recurrence_eq_lem_500

theorem matrix_linear_eq_lem_1510 : IsAbelianHeightsEventuallyPred4 := by
  intro j₀ τ₀ a b c d _ h_step_hyp_15398 matrix_linear_exists_lem_288 h_step_hyp_38926 diff_det_eq_of_matrix_lem_6 hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, h_eq_hyp_9244, h_mem_hyp_4124⟩ := deriv_eventually_lem_6 matrix_linear_exists_lem_288
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have h_step_hyp_62242 : AnalyticAt ℂ (polynomialRingsDef_410 a b c d) τ₀ := matrix_linear_prop_lem_122 (convex_measure_ne_zero_of_norm_lem diff_det_eq_of_matrix_lem_6 h_step_hyp_15398)
  have h_step_hyp_27608 : AnalyticAt ℂ (polynomialRingsDef_410 0 (-1) 1 d₀) τ₀ :=
    matrix_linear_prop_lem_122 (convex_measure_ne_zero_of_norm_lem hR1 h_step_hyp_15398)
  obtain ⟨ψ, hψ, h_ne_zero_hyp_1598, -, hrel⟩ := deriv_eventually_lem_12 he hζ hg hg0 hg1 h_step_hyp_27608 hR h_step_hyp_62242 hfix
    h_eq_hyp_9244 (matrix_linear_eventually_lem_96 h_step_hyp_15398 diff_det_eq_of_matrix_lem_6 hfix hR)
  have h_step_hyp_15548 : Tendsto (polynomialRingsDef_410 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := h_step_hyp_62242.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, h_ne_zero_hyp_1598, ?_, ?_⟩
  · filter_upwards [hrel, h_mem_hyp_4124, h_step_hyp_15548.eventually h_mem_hyp_4124] with τ h1 h2 h3
    rw [h3, h2, h_step_hyp_38926, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds h_mem_hyp_4124] with τ h1 h2
    rw [h2, h_step_hyp_38926]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end Corollaries
