module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2
public import Proofs.PowerSeries.PowerSeriesComplexAnalyticEqZero
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace AuxNs3019

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def aux_sym_4797 (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma complex_analytic_lem_43 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma of_complex_lem_167 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (aux_sym_3585 a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = aux_sym_3585 a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, aux_sym_3585]
  have h1 : UpperHalfPlane.ofComplex (aux_sym_3585 a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma ne_zero_of_complex_lem_50 (z : ℂ) : aux_sym_4797 z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [aux_sym_4797] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma complex_analytic_lem_34 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ aux_sym_4797 z :=
  ((complex_analytic_lem_43 ModularForm.E₄ hz).pow 3).sub
    ((complex_analytic_lem_43 ModularForm.E₆ hz).pow 2)

private lemma eq_of_complex_lem_356 {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    aux_sym_4797 (aux_sym_3585 a b c d z) = (c * z + d) ^ 12 * aux_sym_4797 z := by
  simp only [aux_sym_4797]
  rw [of_complex_lem_167 (k := 4) ModularForm.E₄ h hz,
    of_complex_lem_167 (k := 6) ModularForm.E₆ h hz]
  ring

private lemma complex_analytic_eq_lem_21 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma eventually_nhds_eq_of_complex_lem_4 {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz aux_sym_10234
  by_contra aux_sym_8036
  exact hz ⟨aux_sym_10234, aux_sym_8036⟩

private lemma complex_analytic_lem_8 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (aux_sym_3585 a b c d) τ := by
  unfold aux_sym_3585
  fun_prop (disch := exact h)

private lemma deriv_ne_zero_of_complex_lem {z : ℂ} (hz : 0 < z.im)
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
  apply ne_zero_of_complex_lem_50 z
  rw [aux_sym_4797, hz', h4, h]
  ring

private lemma deriv_ne_zero_of_complex_lem_2 {z : ℂ} (hz : 0 < z.im)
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
  have aux_sym_10106 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply ne_zero_of_complex_lem_50 z
  rw [aux_sym_4797, hz', aux_sym_10106, h]
  ring

private lemma complex_analytic_ne_zero_lem_10 {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (aux_sym_8524 : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (h_step_13602 : 0 < τ₀.im)
    (hR : aux_sym_3585 0 (-1) 1 d₀ τ₀ = τ₀) (aux_sym_706 : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (aux_sym_3585 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / aux_sym_4797 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    complex_analytic_lem_43 f h_step_13602
  have hH := complex_analytic_lem_34 h_step_13602
  obtain ⟨s, hs, hsn⟩ := complex_analytic_eq_lem_21 (h := fun z ↦ 1728 / aux_sym_4797 z)
    (analyticAt_const.div hH (ne_zero_of_complex_lem_50 τ₀))
    (div_ne_zero (by norm_num) (ne_zero_of_complex_lem_50 τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (ne_zero_of_complex_lem_50 z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : aux_sym_3585 0 (-1) 1 d₀ τ₀ = 0 := by simp [aux_sym_3585, h0]
    rw [hR] at this
    rw [this] at h_step_13602
    simp at h_step_13602
  have h_step_24417 : AnalyticAt ℂ (aux_sym_3585 0 (-1) 1 d₀) τ₀ := complex_analytic_lem_8 (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [aux_sym_706], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, aux_sym_706, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have h_step_44942 : ContinuousAt (aux_sym_3585 0 (-1) 1 d₀) τ₀ := h_step_24417.continuousAt
    have aux_sym_6739 : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_step_13602
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have aux_sym_8036 : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (aux_sym_3585 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq h_step_44942 hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have aux_sym_1386 : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [aux_sym_6739, aux_sym_8036] with τ hτ h_step_3369
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, aux_sym_8524, eq_of_complex_lem_356 (by norm_num) hτ]
      have h1 := ne_zero_of_complex_lem_50 τ
      push_cast
      field_simp
    have aux_sym_2439 : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [eventually_nhds_eq_of_complex_lem_4 hqc he aux_sym_1386, aux_sym_6739] with τ hq hτ
    rw [aux_sym_2439] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [of_complex_lem_167 f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def complexDef_461 : ℂ := cexp (2 * Real.pi * I / 3)

private lemma aux_lem_31618 : IsPrimitiveRoot complexDef_461 3 := by
  simpa [complexDef_461] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma aux_eq_zero_lem_288 : complexDef_461 ^ 2 + complexDef_461 + 1 = 0 := by
  have := aux_lem_31618.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma aux_lt_lem_465 : 0 < complexDef_461.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [complexDef_461, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma complex_analytic_ne_zero_lem_6 {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ aux_sym_3585 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (aux_sym_3585 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, aux_sym_7319 τ = aux_sym_7319 τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : aux_sym_3585 0 (-1) 1 0 I   = I := by simp [aux_sym_3585, Complex.div_I]
    have aux_sym_10106 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := of_complex_lem_167              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have h_step_22462 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [h_step_22462] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, h_step_52882, h_step_9107⟩ := complex_analytic_ne_zero_lem_10 (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR aux_sym_10106 (deriv_ne_zero_of_complex_lem hIm aux_sym_10106)
    have aux_sym_5952 : ∀ τ, aux_sym_7319 τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [h_step_9107 τ, aux_sym_7319]
      have h0 := ne_zero_of_complex_lem_50 τ
      simp only [aux_sym_4797] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [h_step_52882] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [aux_sym_5952 τ, aux_sym_5952 I, hg0]
      ring
  · set ρ : ℂ := complexDef_461 with h_step_16157
    have h_step_31378 : τ₀ = ρ := h
    subst h_step_31378
    have hρ : ρ ^ 2 + ρ + 1 = 0 := aux_eq_zero_lem_288
    have h_step_33815 : ρ ^ 3 = 1 := aux_lem_31618.pow_eq_one
    have hIm : 0 < ρ.im := aux_lt_lem_465
    have h_step_36804 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : aux_sym_3585 0 (-1) 1 1 ρ = ρ := by
      rw [aux_sym_3585, div_eq_iff (by push_cast; simpa using h_step_36804)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * h_step_33815
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      aux_lem_31618.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := of_complex_lem_167 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, h_step_52882, h_step_9107⟩ := complex_analytic_ne_zero_lem_10 (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (deriv_ne_zero_of_complex_lem_2 hIm h4)
    have aux_sym_5952 : ∀ τ, aux_sym_7319 τ = g τ ^ 3 := by
      intro τ
      rw [h_step_9107 τ, aux_sym_7319]
      simp only [aux_sym_4797]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [h_step_52882] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [aux_sym_5952 τ, aux_sym_5952 ρ, hg0]
      ring

private lemma aux_ne_zero_lem_6 {a b c d : ℤ} (aux_sym_6395 : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have aux_sym_6739 : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp aux_sym_6739).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at aux_sym_6395

private lemma of_complex_lem_798 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    aux_sym_3585 a b c d (aux_sym_3585 a' b' c' d' τ) =
      aux_sym_3585 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [aux_sym_3585]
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

private lemma complex_eq_zero_lem_12 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : aux_sym_3585 a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [aux_sym_3585, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma eq_zero_of_complex_lem_60 {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have aux_sym_6739 : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp aux_sym_6739).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma eq_of_complex_lem_588 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := eq_zero_of_complex_lem_60 (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma eventually_nhds_of_complex_lem_5 {a b c d d₀ : ℤ} {τ₀ : ℂ} (h_step_13602 : 0 < τ₀.im)
    (aux_sym_6395 : 0 < a * d - b * c) (hfix : aux_sym_3585 a b c d τ₀ = τ₀)
    (hR : aux_sym_3585 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, aux_sym_3585 0 (-1) 1 d₀ (aux_sym_3585 a b c d τ) =
      aux_sym_3585 a b c d (aux_sym_3585 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := complex_eq_zero_lem_12 (aux_ne_zero_lem_6 aux_sym_6395 h_step_13602) hfix
  have e2 := complex_eq_zero_lem_12 (aux_ne_zero_lem_6 hR1 h_step_13602) hR
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := eq_of_complex_lem_588 h_step_13602.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_step_13602] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [of_complex_lem_798 (aux_ne_zero_lem_6 aux_sym_6395 hτ'), of_complex_lem_798 (aux_ne_zero_lem_6 hR1 hτ')]
  congr 1 <;> first | linear_combination aux_sym_5336 | linear_combination -aux_sym_5336 | linear_combination aux_sym_3657 |
    linear_combination -aux_sym_5555

theorem aux_lem_3648 : complexAnalyticEventuallyDef_21 := by
  intro j₀ τ₀ a b c d _ h_step_13602 aux_sym_2202 h_step_34390 aux_sym_6395 hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, h_step_52882, h_step_52986⟩ := complex_analytic_ne_zero_lem_6 aux_sym_2202
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have h_step_55108 : AnalyticAt ℂ (aux_sym_3585 a b c d) τ₀ := complex_analytic_lem_8 (aux_ne_zero_lem_6 aux_sym_6395 h_step_13602)
  have h_step_24417 : AnalyticAt ℂ (aux_sym_3585 0 (-1) 1 d₀) τ₀ :=
    complex_analytic_lem_8 (aux_ne_zero_lem_6 hR1 h_step_13602)
  obtain ⟨ψ, hψ, h_step_43690, -, hrel⟩ := complex_analytic_eq_zero_lem_4 he hζ hg hg0 hg1 h_step_24417 hR h_step_55108 hfix
    h_step_52882 (eventually_nhds_of_complex_lem_5 h_step_13602 aux_sym_6395 hfix hR)
  have h_step_13727 : Tendsto (aux_sym_3585 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := h_step_55108.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, h_step_43690, ?_, ?_⟩
  · filter_upwards [hrel, h_step_52986, h_step_13727.eventually h_step_52986] with τ h1 h2 h3
    rw [h3, h2, h_step_34390, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds h_step_52986] with τ h1 h2
    rw [h2, h_step_34390]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end AuxNs3019
