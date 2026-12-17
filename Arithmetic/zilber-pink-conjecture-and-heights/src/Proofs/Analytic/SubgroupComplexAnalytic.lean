import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace aux_sym_2662.Z.SubgroupComplexNs5

noncomputable section

theorem deriv_of_complex_lem_52 (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem complex_ne_zero_lem_2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem deriv_of_complex_norm_lem {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (deriv_of_complex_lem_52 τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ complex_ne_zero_lem_2, mul_one]

theorem complex_analytic_of_deriv_lem {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem tendsto_nhds_of_complex_lem_11 {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (complex_analytic_of_deriv_lem hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (deriv_of_complex_norm_lem hper hdiff τ).symm)

theorem tendsto_nhds_of_complex_lem_24 {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((complex_analytic_of_deriv_lem hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem complex_lem_366 : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem complex_deriv_of_norm_lem_9 (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos complex_lem_366 E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem aux_eq_lem_7218 : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (complex_analytic_of_deriv_lem complex_deriv_of_norm_lem_9) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem complex_lem_268 {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem complex_deriv_of_norm_lem_10 {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem aux_eq_lem_13737 {k : ℕ} (hk : 3 ≤ k) (aux_sym_969 : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (complex_analytic_of_deriv_lem (complex_deriv_of_norm_lem_10 _)) (complex_lem_268 _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (complex_analytic_of_deriv_lem (complex_deriv_of_norm_lem_10 _)) (complex_lem_268 _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk aux_sym_969

theorem eq_zero_of_complex_tendsto_lem_3 {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := complex_lem_268 f
  have han := complex_analytic_of_deriv_lem (complex_deriv_of_norm_lem_10 f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem aux_sym_6526 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem complex_deriv_lem_12 (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem complex_eq_lem_577 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem aux_eq_lem_8474 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (complex_eq_lem_577 f γ) z
  rwa [SL_slash_apply] at h

def aux_decl_137 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def aux_decl_48 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def aux_sym_8244 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem aux_sym_9247 {d c e2 h_step_10863 aux_sym_755 A B aux_sym_8862 : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : h_step_10863 - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : aux_sym_8862 * (d ^ 4)⁻¹ = aux_sym_755) :
    (A - (B ^ 2 - aux_sym_8862) / 12) * (d ^ 4)⁻¹ = h_step_10863 - (e2 ^ 2 - aux_sym_755) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - aux_sym_8862) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + aux_sym_8862 * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, aux_sym_6526]
  ring

theorem aux_eq_lem_12158 (γ : SL(2, ℤ)) : aux_decl_137 ∣[(4 : ℤ)] γ = aux_decl_137 := by
  funext z
  rw [SL_slash_apply]
  have aux_sym_6653 : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((complex_deriv_lem_12 γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := aux_eq_lem_8474 E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have aux_sym_755 : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_step_45669 : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [h_step_45669] at h2
  rw [aux_sym_755] at h3 ⊢
  push_cast at h2
  unfold aux_decl_137
  exact aux_sym_9247 (c := ((γ 1 0 : ℤ) : ℂ)) aux_sym_6653 (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem aux_eq_lem_3796 (γ : SL(2, ℤ)) : aux_decl_48 ∣[(6 : ℤ)] γ = aux_decl_48 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (complex_eq_lem_577 E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have aux_sym_10106 := aux_eq_lem_8474 E₆ γ z
  unfold aux_decl_48
  push_cast at hs aux_sym_10106 ⊢
  norm_num at hs aux_sym_10106 ⊢
  linear_combination hs + aux_sym_10106 / 3

theorem aux_lem_22839 : MDiff aux_decl_137 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem tendsto_nhds_lem_285 : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := tendsto_nhds_of_complex_lem_24 complex_lem_366 complex_deriv_of_norm_lem_9
  rwa [aux_eq_lem_7218] at h

theorem tendsto_nhds_lem_85 {k : ℕ} (hk : 3 ≤ k) (aux_sym_969 : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := tendsto_nhds_of_complex_lem_24 (complex_lem_268 (E hk)) (complex_deriv_of_norm_lem_10 (E hk))
  rwa [aux_eq_lem_13737 hk aux_sym_969] at h

theorem tendsto_nhds_lem_306 : Tendsto aux_decl_137 atImInfty (𝓝 0) := by
  have h := (tendsto_nhds_of_complex_lem_11 complex_lem_366 complex_deriv_of_norm_lem_9).sub
    (((tendsto_nhds_lem_285.pow 2).sub (tendsto_nhds_lem_85 (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem aux_eq_lem_2888 (γ : SL(2, ℤ)) : aux_sym_8244 ∣[(8 : ℤ)] γ = aux_sym_8244 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (complex_eq_lem_577 E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := aux_eq_lem_8474 E₄ γ z
  unfold aux_sym_8244
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have h_step_53431 := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + h_step_53431 / 2

theorem aux_lem_4963 : MDiff aux_decl_48 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem aux_lem_23315 : MDiff aux_sym_8244 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem tendsto_nhds_lem_237 : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_nhds_lem_85 _ ⟨2, rfl⟩

theorem tendsto_nhds_lem_108 : Tendsto (⇑E₆) atImInfty (𝓝 1) := tendsto_nhds_lem_85 _ ⟨3, rfl⟩

theorem tendsto_nhds_lem_273 : Tendsto aux_decl_48 atImInfty (𝓝 0) := by
  have h := ((tendsto_nhds_of_complex_lem_11 (complex_lem_268 E₄) (complex_deriv_of_norm_lem_10 E₄)).sub
    ((tendsto_nhds_lem_285.const_mul (4 * 12⁻¹)).mul tendsto_nhds_lem_237)).add (tendsto_nhds_lem_108.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem tendsto_nhds_lem_282 : Tendsto aux_sym_8244 atImInfty (𝓝 0) := by
  have h := ((tendsto_nhds_of_complex_lem_11 (complex_lem_268 E₆) (complex_deriv_of_norm_lem_10 E₆)).sub
    ((tendsto_nhds_lem_285.const_mul (6 * 12⁻¹)).mul tendsto_nhds_lem_108)).add ((tendsto_nhds_lem_237.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem aux_eq_zero_lem_929 : aux_decl_137 = 0 := eq_zero_of_complex_tendsto_lem_3 (k := 4) (by norm_num) aux_decl_137 aux_eq_lem_12158 aux_lem_22839 tendsto_nhds_lem_306

theorem aux_eq_zero_lem_318 : aux_decl_48 = 0 := eq_zero_of_complex_tendsto_lem_3 (k := 6) (by norm_num) aux_decl_48 aux_eq_lem_3796 aux_lem_4963 tendsto_nhds_lem_273

theorem aux_eq_zero_lem_1433 : aux_sym_8244 = 0 := eq_zero_of_complex_tendsto_lem_3 (k := 8) (by norm_num) aux_sym_8244 aux_eq_lem_2888 aux_lem_23315 tendsto_nhds_lem_282

theorem aux_lem_14618 : aux_sym_1902 := by
  intro τ
  have a := congrFun aux_eq_zero_lem_929 τ
  have b := congrFun aux_eq_zero_lem_318 τ
  have c := congrFun aux_eq_zero_lem_1433 τ
  simp only [aux_decl_137, aux_decl_48, aux_sym_8244, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem complex_iff_lem_65 (f : auxDef_1609 → ℂ) :
    f ∈ aux_sym_10665 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : auxDef_1609, f t = F t := Iff.rfl

theorem mem_of_complex_lem_177 {φ : ℍ → ℂ} (hφ : MDiff φ) {z : auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_10665)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ aux_sym_10665 := by
  rw [complex_iff_lem_65] at h_step_19002 ⊢
  obtain ⟨F, hF, h_step_10735⟩ := h_step_19002
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have h_step_33499 : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from h_step_10735 ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) h_step_33499
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← h_step_10735 t, ofComplex_apply_of_im_pos (hz t)]

theorem deriv_eq_of_complex_lem_10 {f : auxDef_1609 → ℂ} {H : ℝ → ℂ} (hH : ∀ t : auxDef_1609, f t = H t) (s : auxDef_1609) :
    aux_decl_179 f s = deriv H s := by
  unfold aux_decl_179
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [complexDef_51, dif_pos ht, hH]

theorem deriv_of_complex_analytic_lem {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (h_step_33499 : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_step_33499⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, h_step_33499⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_step_33499⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ complex_ne_zero_lem_2, one_mul]
  rw [← h3]
  exact h2

theorem deriv_of_complex_lem_41 {φ : ℍ → ℂ} (hφ : MDiff φ) {z : auxDef_1609 → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (h_step_10735 : ∀ t : auxDef_1609, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : auxDef_1609) :
    aux_decl_179 (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : auxDef_1609, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← h_step_10735 t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← h_step_10735 s]; exact hz s
  rw [deriv_eq_of_complex_lem_10 (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (deriv_of_complex_analytic_lem hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (h_step_10735 s).symm
  rw [he]

theorem aux_ne_zero_lem_1185 (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem aux_eq_lem_5499 (τ : ℍ) : aux_sym_1422.aux_sym_8934 τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [aux_sym_1422.aux_sym_8934]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem complex_deriv_lt_lem_7 : DifferentiableOn ℂ aux_sym_2662.aux_sym_5590 {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact aux_ne_zero_lem_1185 (ofComplex w)
  · intro w hw
    change aux_sym_2662.aux_sym_5590 w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [aux_sym_2662.aux_sym_5590, dif_pos (show 0 < w.im from hw), aux_eq_lem_5499, ofComplex_apply_of_im_pos hw]

theorem ne_of_complex_lem_15 (c : ℂ) : ∃ τ : ℍ, aux_sym_1422.aux_sym_8934 τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using tendsto_nhds_lem_237.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((tendsto_nhds_lem_237.pow 3).sub (tendsto_nhds_lem_108.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [aux_eq_lem_5499] at h3
    rw [← h3]
    field_simp [aux_ne_zero_lem_1185 τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem eventually_nhds_ne_of_complex_lem (aux_sym_6643 : ℂ) (hw0 : 0 < aux_sym_6643.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] aux_sym_6643, aux_sym_2662.aux_sym_5590 w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have h_step_12015 := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (complex_deriv_lt_lem_7.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := ne_of_complex_lem_15 c
  apply hτ
  have h5 := h_step_12015 (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [aux_sym_2662.aux_sym_5590, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem ne_of_complex_lem_7 (z : auxDef_1609 → ℂ) (h_step_19002 : z ∈ aux_sym_10665) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : auxDef_1609, z s ≠ z s') → ∃ s s' : auxDef_1609, aux_sym_2662.aux_sym_5590 (z s) ≠ aux_sym_2662.aux_sym_5590 (z s') := by
  rw [complex_iff_lem_65] at h_step_19002
  obtain ⟨F, hF, h_step_10735⟩ := h_step_19002
  rintro ⟨s1, s2, aux_sym_8036⟩
  by_contra hcon
  push Not at hcon
  apply aux_sym_8036
  have h_step_33499 : 0 < (F s1).im := by rw [← h_step_10735 s1]; exact hz s1
  have h_step_25427 : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra aux_sym_6672
    rw [Filter.not_frequently] at aux_sym_6672
    have aux_sym_5952 := eventually_nhds_ne_of_complex_lem (F s1) h_step_33499 (aux_sym_2662.aux_sym_5590 (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) aux_sym_6672
    have h1 := hT.eventually aux_sym_5952
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [h_step_10735 ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 h_step_25427
  rw [h_step_10735 s1, h_step_10735 s2]
  exact (hconst s2.2).symm

end

end aux_sym_2662.Z.SubgroupComplexNs5

namespace aux_sym_2662.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm SubgroupComplexNs5

theorem aux_lem_13446 : aux_sym_2662.Z.aux_sym_1902 := aux_lem_14618

theorem aux_lem_13394 : aux_sym_2662.Z.aux_sym_9861 := by
  intro z h_step_19002 hz
  have h_step_41588 := h_step_19002
  rw [complex_iff_lem_65] at h_step_41588
  obtain ⟨F, hF, h_step_10735⟩ := h_step_41588
  refine ⟨?_, mem_of_complex_lem_177 E2_mdifferentiable h_step_19002 hz, mem_of_complex_lem_177 (ModularFormClass.holo E₄) h_step_19002 hz,
    mem_of_complex_lem_177 (ModularFormClass.holo E₆) h_step_19002 hz, ?_, ne_of_complex_lem_7 z h_step_19002 hz⟩
  · rw [complex_iff_lem_65]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [h_step_10735 t]
    ring
  · intro s
    dsimp only
    have hP := deriv_of_complex_lem_41 E2_mdifferentiable hF h_step_10735 hz s
    have hQ := deriv_of_complex_lem_41 (ModularFormClass.holo E₄) hF h_step_10735 hz s
    have hR := deriv_of_complex_lem_41 (ModularFormClass.holo E₆) hF h_step_10735 hz s
    have ht : aux_decl_179 (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [deriv_eq_of_complex_lem_10 (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [h_step_10735 t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, aux_sym_1252⟩ := aux_lem_13446 ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, aux_sym_1252]
    refine ⟨by ring, by ring, by ring, fun h => aux_ne_zero_lem_1185 ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [aux_sym_2662.auxDef_2825, aux_sym_2662.aux_sym_5590, dif_pos (hz s), aux_eq_lem_5499]

end aux_sym_2662.Z
