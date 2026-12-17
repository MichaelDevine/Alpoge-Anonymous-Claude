module
public import Proofs.General.AuxModule139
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

private lemma complex_deriv_lem_150 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    HasDerivAt (aux_sym_3585 a b c d) ((a * d - b * c) / ((c : ℂ) * τ + d) ^ 2) τ := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ (a : ℂ) * τ + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun τ : ℂ ↦ (c : ℂ) * τ + d) c τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  convert h1.div h2 h using 1
  · funext x
    simp [aux_sym_3585]
  · ring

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

private lemma eventually_nhds_ne_zero_of_complex_lem {c d z₀ : ℂ} (h : c * z₀ + d ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, c * z + d ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ c * z + d) z₀).eventually_ne h

theorem aux_sym_8478 {p : ℕ} {j₀ : ℤ} {u : ℂ} (hp : p.Prime)
    (hu : auxDef_1142 p j₀ u) :
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ aux_sym_3585 a b c d τ₀ = τ₀ ∧
      deriv (aux_sym_3585 a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (aux_sym_3585 a b c d τ) = aux_sym_3585 a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, aux_sym_7319 τ = j₀ + g τ ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hu⟩ | ⟨rfl, hθ, hab, hu⟩⟩ := hu
  · obtain ⟨β, hβ, h_step_6493⟩ : ∃ β : ℤ, (β : ℂ) * I = b * θ ∧ β ^ 2 = b ^ 2 := by
      have h : (θ - I) * (θ + I) = 0 := by linear_combination hθ - I_sq
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨b, by rw [sub_eq_zero.mp h], rfl⟩
      · exact ⟨-b, by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring, by ring⟩
    rw [← hβ] at hu
    have aux_sym_6395 : a * a - β * (-β) = (p : ℤ) := by linear_combination hab + h_step_6493
    set D : ℂ := ((-β : ℤ) : ℂ) * I + (a : ℤ) with h_step_29743
    have h_step_29449 : (p : ℂ) = (a + β * I) * D := by
      have : ((a * a - β * (-β) : ℤ) : ℂ) = p := by exact_mod_cast aux_sym_6395
      push_cast at this
      rw [h_step_29743]
      push_cast
      linear_combination -this + (β : ℂ) ^ 2 * I_sq
    have hP : (a : ℂ) + β * I ≠ 0 := fun h ↦ hp0 (by rw [h_step_29449, h, zero_mul])
    have hD : D ≠ 0 := fun h ↦ hp0 (by rw [h_step_29449, h, mul_zero])
    rw [h_step_29449] at hu
    have h_step_51465 : u * D ^ 2 = ((a : ℂ) + β * I) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP) (by linear_combination hu)
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : aux_sym_3585 0 (-1) 1 0 I = I := by simp [aux_sym_3585, Complex.div_I]
    have aux_sym_10106 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := of_complex_lem_167 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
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
    have h_step_26455 : ((-β : ℤ) : ℂ) * I + (a : ℤ) ≠ 0 := hD
    have hAI : (a : ℂ) * I + β ≠ 0 := by
      rw [show (a : ℂ) * I + β = I * D by rw [h_step_29743]; push_cast; linear_combination (β : ℂ) * I_sq]
      exact mul_ne_zero I_ne_zero hD
    refine ⟨g, aux_sym_3585 0 (-1) 1 0, I, -1, 2, a, β, -β, a, by norm_num,
      IsPrimitiveRoot.neg_one 0 (by norm_num), hIm, aux_sym_6395, hg, hg0, hg1,
      complex_analytic_lem_8 (by simp), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aux_sym_3585, div_eq_iff h_step_26455]
      push_cast
      linear_combination (β : ℂ) * I_sq
    · rw [(complex_deriv_lem_150 h_step_26455).deriv]
      have hN : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) - ((β : ℤ) : ℂ) * ((-β : ℤ) : ℂ) = p := by
        exact_mod_cast aux_sym_6395
      rw [hN, ← h_step_29743, h_step_29449, show (a + β * I) * D / D ^ 2 = (a + β * I) / D by field_simp,
        div_pow, div_eq_iff (pow_ne_zero 2 hD)]
      linear_combination -h_step_51465
    · filter_upwards [h_step_52882] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · have h1 : ∀ᶠ τ in 𝓝 I, τ ≠ 0 := continuousAt_id.eventually_ne I_ne_zero
      have h2 : ∀ᶠ τ in 𝓝 I, ((-β : ℤ) : ℂ) * τ + (a : ℤ) ≠ 0 := eventually_nhds_ne_zero_of_complex_lem h_step_26455
      have h3 : ∀ᶠ τ in 𝓝 I, (a : ℂ) * τ + β ≠ 0 := eventually_nhds_ne_zero_of_complex_lem hAI
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      push_cast at h2 ⊢
      have h_step_54981 : (β : ℂ) + a * τ ≠ 0 := by rw [add_comm]; exact h3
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
      simp only [aux_sym_3585]
      push_cast
      simpa using key
    · filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hIm] with τ hτ
      rw [h_step_9107 τ, aux_sym_7319]
      have h0 := ne_zero_of_complex_lem_50 τ
      simp only [aux_sym_4797] at h0 ⊢
      push_cast
      field_simp
      ring
  · set ρ : ℂ := complexDef_461 with h_step_16157
    have hρ : ρ ^ 2 + ρ + 1 = 0 := aux_eq_zero_lem_288
    have h_step_33815 : ρ ^ 3 = 1 := aux_lem_31618.pow_eq_one
    have hIm : 0 < ρ.im := aux_lt_lem_465
    obtain ⟨x, y, hxy, aux_sym_6395⟩ : ∃ x y : ℤ, (x : ℂ) - y * ρ = a + b * θ ∧
        x * (x + y) - (-y) * y = (p : ℤ) := by
      have h : (θ - ρ) * (θ + 1 + ρ) = 0 := by linear_combination hθ - hρ
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨a, -b, by rw [sub_eq_zero.mp h]; push_cast; ring, by linear_combination hab⟩
      · exact ⟨a - b, b, by rw [show θ = -1 - ρ by linear_combination h]; push_cast; ring,
          by linear_combination hab⟩
    rw [← hxy] at hu
    set α : ℂ := ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) with h_step_13009
    have h_step_23687 : (p : ℂ) = α * (x - y * ρ) := by
      have : ((x * (x + y) - (-y) * y : ℤ) : ℂ) = p := by exact_mod_cast aux_sym_6395
      push_cast at this
      rw [h_step_13009]
      push_cast
      linear_combination -this + (y : ℂ) ^ 2 * hρ
    have hP : (x : ℂ) - y * ρ ≠ 0 := fun h ↦ hp0 (by rw [h_step_23687, h, mul_zero])
    have hα : α ≠ 0 := fun h ↦ hp0 (by rw [h_step_23687, h, zero_mul])
    rw [h_step_23687] at hu
    have h_step_51533 : u * α ^ 3 = ((x : ℂ) - y * ρ) ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 3 hP) (by linear_combination hu)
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
    have h_step_40504 : ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) ≠ 0 := hα
    have hB : ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) ≠ 0 := by
      rw [show ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) = α * (ρ + 1) by
        rw [h_step_13009]; push_cast; linear_combination (-(y : ℂ)) * hρ]
      exact mul_ne_zero hα h_step_36804
    refine ⟨g, aux_sym_3585 0 (-1) 1 1, ρ, ρ ^ 2, 3, x, -y, y, x + y, by norm_num, hprim, hIm, aux_sym_6395,
      hg, hg0, hg1, complex_analytic_lem_8 (by push_cast; simpa using h_step_36804), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aux_sym_3585, div_eq_iff h_step_40504]
      push_cast
      linear_combination (-(y : ℂ)) * hρ
    · rw [(complex_deriv_lem_150 h_step_40504).deriv]
      have hN : ((x : ℤ) : ℂ) * ((x + y : ℤ) : ℂ) - ((-y : ℤ) : ℂ) * ((y : ℤ) : ℂ) = p := by
        exact_mod_cast aux_sym_6395
      rw [hN, ← h_step_13009, h_step_23687,
        show α * ((x : ℂ) - y * ρ) / α ^ 2 = ((x : ℂ) - y * ρ) / α by field_simp, div_pow,
        div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination -h_step_51533
    · filter_upwards [h_step_52882] with τ h
      rw [h, hζ]
    · have h1 : ∀ᶠ τ in 𝓝 ρ, (1 : ℂ) * τ + 1 ≠ 0 := eventually_nhds_ne_zero_of_complex_lem (by simpa using h_step_36804)
      have h2 : ∀ᶠ τ in 𝓝 ρ, ((y : ℤ) : ℂ) * τ + ((x + y : ℤ) : ℂ) ≠ 0 := eventually_nhds_ne_zero_of_complex_lem h_step_40504
      have h3 : ∀ᶠ τ in 𝓝 ρ, ((x + y : ℤ) : ℂ) * τ + (x : ℤ) ≠ 0 := eventually_nhds_ne_zero_of_complex_lem hB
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
      simp only [aux_sym_3585]
      push_cast
      simpa using key
    · filter_upwards with τ
      rw [h_step_9107 τ, aux_sym_7319]
      simp only [aux_sym_4797]
      push_cast
      ring

end AuxNs3019
