module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart101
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

private lemma has_deriv_prop_lem_26 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    HasDerivAt (polynomialRingsDef_410 a b c d) ((a * d - b * c) / ((c : ℂ) * τ + d) ^ 2) τ := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ (a : ℂ) * τ + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun τ : ℂ ↦ (c : ℂ) * τ + d) c τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  convert h1.div h2 h using 1
  · funext x
    simp [polynomialRingsDef_410]
  · ring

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

private lemma matrix_linear_eventually_lem_28 {c d z₀ : ℂ} (h : c * z₀ + d ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, c * z + d ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ c * z + d) z₀).eventually_ne h

theorem deriv_eventually_of_prime_lem {p : ℕ} {j₀ : ℤ} {u : ℂ} (hp : p.Prime)
    (hu : IsAbelianHeightsExistsPred16 p j₀ u) :
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ polynomialRingsDef_410 a b c d τ₀ = τ₀ ∧
      deriv (polynomialRingsDef_410 a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (polynomialRingsDef_410 a b c d τ) = polynomialRingsDef_410 a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 τ = j₀ + g τ ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hu⟩ | ⟨rfl, hθ, hab, hu⟩⟩ := hu
  · obtain ⟨β, hβ, h_le_hyp_1730⟩ : ∃ β : ℤ, (β : ℂ) * I = b * θ ∧ β ^ 2 = b ^ 2 := by
      have h : (θ - I) * (θ + I) = 0 := by linear_combination hθ - I_sq
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨b, by rw [sub_eq_zero.mp h], rfl⟩
      · exact ⟨-b, by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring, by ring⟩
    rw [← hβ] at hu
    have diff_det_eq_of_matrix_lem_6 : a * a - β * (-β) = (p : ℤ) := by linear_combination hab + h_le_hyp_1730
    set D : ℂ := ((-β : ℤ) : ℂ) * I + (a : ℤ) with h_step_hyp_33764
    have h_eq_hyp_5072 : (p : ℂ) = (a + β * I) * D := by
      have : ((a * a - β * (-β) : ℤ) : ℂ) = p := by exact_mod_cast diff_det_eq_of_matrix_lem_6
      push_cast at this
      rw [h_step_hyp_33764]
      push_cast
      linear_combination -this + (β : ℂ) ^ 2 * I_sq
    have hP : (a : ℂ) + β * I ≠ 0 := fun h ↦ hp0 (by rw [h_eq_hyp_5072, h, zero_mul])
    have hD : D ≠ 0 := fun h ↦ hp0 (by rw [h_eq_hyp_5072, h, mul_zero])
    rw [h_eq_hyp_5072] at hu
    have h_coeff_hyp_80 : u * D ^ 2 = ((a : ℂ) + β * I) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP) (by linear_combination hu)
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : polynomialRingsDef_410 0 (-1) 1 0 I = I := by simp [polynomialRingsDef_410, Complex.div_I]
    have core_arithmetic_eq_lem_23628 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := matrix_linear_eq_lem_2730 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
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
    have h_eq_hyp_4562 : ((-β : ℤ) : ℂ) * I + (a : ℤ) ≠ 0 := hD
    have hAI : (a : ℂ) * I + β ≠ 0 := by
      rw [show (a : ℂ) * I + β = I * D by rw [h_step_hyp_33764]; push_cast; linear_combination (β : ℂ) * I_sq]
      exact mul_ne_zero I_ne_zero hD
    refine ⟨g, polynomialRingsDef_410 0 (-1) 1 0, I, -1, 2, a, β, -β, a, by norm_num,
      IsPrimitiveRoot.neg_one 0 (by norm_num), hIm, diff_det_eq_of_matrix_lem_6, hg, hg0, hg1,
      matrix_linear_prop_lem_122 (by simp), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [polynomialRingsDef_410, div_eq_iff h_eq_hyp_4562]
      push_cast
      linear_combination (β : ℂ) * I_sq
    · rw [(has_deriv_prop_lem_26 h_eq_hyp_4562).deriv]
      have hN : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) - ((β : ℤ) : ℂ) * ((-β : ℤ) : ℂ) = p := by
        exact_mod_cast diff_det_eq_of_matrix_lem_6
      rw [hN, ← h_step_hyp_33764, h_eq_hyp_5072, show (a + β * I) * D / D ^ 2 = (a + β * I) / D by field_simp,
        div_pow, div_eq_iff (pow_ne_zero 2 hD)]
      linear_combination -h_coeff_hyp_80
    · filter_upwards [h_eq_hyp_9244] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · have h1 : ∀ᶠ τ in 𝓝 I, τ ≠ 0 := continuousAt_id.eventually_ne I_ne_zero
      have h2 : ∀ᶠ τ in 𝓝 I, ((-β : ℤ) : ℂ) * τ + (a : ℤ) ≠ 0 := matrix_linear_eventually_lem_28 h_eq_hyp_4562
      have h3 : ∀ᶠ τ in 𝓝 I, (a : ℂ) * τ + β ≠ 0 := matrix_linear_eventually_lem_28 hAI
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      push_cast at h2 ⊢
      have h_eq_hyp_9622 : (β : ℂ) + a * τ ≠ 0 := by rw [add_comm]; exact h3
      have h2' : (a : ℂ) - τ * β ≠ 0 := fun h ↦ by
        apply h2
        linear_combination h
      have h4 : (a : ℂ) + β * τ⁻¹ ≠ 0 := by
        rw [show (a : ℂ) + β * τ⁻¹ = (a * τ + β) / τ by field_simp]
        exact div_ne_zero h3 h1
      have key : ((0 : ℂ) * ((a * τ + β) / (-β * τ + a)) + -1) /
            (1 * ((a * τ + β) / (-β * τ + a)) + 0) =
          (a * (-1 / τ) + β) / (-β * (-1 / τ) + a) := by
        have hm0 : ((a : ℂ) * τ + β) / (-β * τ + a) ≠ 0 := div_ne_zero h3 h2
        rw [show (a : ℂ) * (-1 / τ) + β = (β * τ - a) / τ by field_simp; ring,
          show -(β : ℂ) * (-1 / τ) + a = (a * τ + β) / τ by field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, add_zero,
          div_eq_div_iff hm0 h3, mul_div_assoc', eq_div_iff h2]
        ring
      simp only [polynomialRingsDef_410]
      push_cast
      simpa using key
    · filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hIm] with τ hτ
      rw [h_ne_zero_hyp_298 τ, polynomialRingsDef_838]
      have h0 := matrix_linear_ne_zero_lem_448 τ
      simp only [zetaLseriesDef_2] at h0 ⊢
      push_cast
      field_simp
      ring
  · set ρ : ℂ := matrixLinearDef_1166 with h_step_hyp_18288
    have hρ : ρ ^ 2 + ρ + 1 = 0 := matrix_linear_eq_zero_lem_196
    have h_le_hyp_9498 : ρ ^ 3 = 1 := matrix_linear_eq_zero_lem_1606.pow_eq_one
    have hIm : 0 < ρ.im := matrix_linear_lt_lem_156
    obtain ⟨x, y, hxy, diff_det_eq_of_matrix_lem_6⟩ : ∃ x y : ℤ, (x : ℂ) - y * ρ = a + b * θ ∧
        x * (x + y) - (-y) * y = (p : ℤ) := by
      have h : (θ - ρ) * (θ + 1 + ρ) = 0 := by linear_combination hθ - hρ
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨a, -b, by rw [sub_eq_zero.mp h]; push_cast; ring, by linear_combination hab⟩
      · exact ⟨a - b, b, by rw [show θ = -1 - ρ by linear_combination h]; push_cast; ring,
          by linear_combination hab⟩
    rw [← hxy] at hu
    set α : ℂ := ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) with h_step_hyp_14762
    have h_eq_hyp_4178 : (p : ℂ) = α * (x - y * ρ) := by
      have : ((x * (x + y) - (-y) * y : ℤ) : ℂ) = p := by exact_mod_cast diff_det_eq_of_matrix_lem_6
      push_cast at this
      rw [h_step_hyp_14762]
      push_cast
      linear_combination -this + (y : ℂ) ^ 2 * hρ
    have hP : (x : ℂ) - y * ρ ≠ 0 := fun h ↦ hp0 (by rw [h_eq_hyp_4178, h, mul_zero])
    have hα : α ≠ 0 := fun h ↦ hp0 (by rw [h_eq_hyp_4178, h, zero_mul])
    rw [h_eq_hyp_4178] at hu
    have h_step_hyp_58234 : u * α ^ 3 = ((x : ℂ) - y * ρ) ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 3 hP) (by linear_combination hu)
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
    have h_ne_zero_hyp_1460 : ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) ≠ 0 := hα
    have hB : ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) ≠ 0 := by
      rw [show ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) = α * (ρ + 1) by
        rw [h_step_hyp_14762]; push_cast; linear_combination (-(y : ℂ)) * hρ]
      exact mul_ne_zero hα h_le_hyp_10326
    refine ⟨g, polynomialRingsDef_410 0 (-1) 1 1, ρ, ρ ^ 2, 3, x, -y, y, x + y, by norm_num, hprim, hIm, diff_det_eq_of_matrix_lem_6,
      hg, hg0, hg1, matrix_linear_prop_lem_122 (by push_cast; simpa using h_le_hyp_10326), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [polynomialRingsDef_410, div_eq_iff h_ne_zero_hyp_1460]
      push_cast
      linear_combination (-(y : ℂ)) * hρ
    · rw [(has_deriv_prop_lem_26 h_ne_zero_hyp_1460).deriv]
      have hN : ((x : ℤ) : ℂ) * ((x + y : ℤ) : ℂ) - ((-y : ℤ) : ℂ) * ((y : ℤ) : ℂ) = p := by
        exact_mod_cast diff_det_eq_of_matrix_lem_6
      rw [hN, ← h_step_hyp_14762, h_eq_hyp_4178,
        show α * ((x : ℂ) - y * ρ) / α ^ 2 = ((x : ℂ) - y * ρ) / α by field_simp, div_pow,
        div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination -h_step_hyp_58234
    · filter_upwards [h_eq_hyp_9244] with τ h
      rw [h, hζ]
    · have h1 : ∀ᶠ τ in 𝓝 ρ, (1 : ℂ) * τ + 1 ≠ 0 := matrix_linear_eventually_lem_28 (by simpa using h_le_hyp_10326)
      have h2 : ∀ᶠ τ in 𝓝 ρ, ((y : ℤ) : ℂ) * τ + ((x + y : ℤ) : ℂ) ≠ 0 := matrix_linear_eventually_lem_28 h_ne_zero_hyp_1460
      have h3 : ∀ᶠ τ in 𝓝 ρ, ((x + y : ℤ) : ℂ) * τ + (x : ℤ) ≠ 0 := matrix_linear_eventually_lem_28 hB
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      rw [one_mul] at h1
      push_cast at h2 h3
      have key : ((0 : ℂ) * ((x * τ + -y) / (y * τ + (x + y))) + -1) /
            (1 * ((x * τ + -y) / (y * τ + (x + y))) + 1) =
          (x * (-1 / (τ + 1)) + -y) / (y * (-1 / (τ + 1)) + (x + y)) := by
        rw [show (x : ℂ) * (-1 / (τ + 1)) + -y = -(y * τ + (x + y)) / (τ + 1) by field_simp; ring,
          show (y : ℂ) * (-1 / (τ + 1)) + (x + y) = ((x + y) * τ + x) / (τ + 1) by
            field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, div_add_one h2,
          show (x : ℂ) * τ + -y + (y * τ + (x + y)) = (x + y) * τ + x by ring,
          div_div_eq_mul_div]
        ring
      simp only [polynomialRingsDef_410]
      push_cast
      simpa using key
    · filter_upwards with τ
      rw [h_ne_zero_hyp_298 τ, polynomialRingsDef_838]
      simp only [zetaLseriesDef_2]
      push_cast
      ring

end Corollaries
