import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

theorem aux_sym_4701 (hL : numberFieldComplexDerivDef_5) (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K]
    {s : ℂ} (h : aux_sym_7919 hFE K s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, h_step_38057, h_step_1431, h_step_46335⟩ := hL K
  have ha : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    exact_mod_cast abs_ne_zero.mpr this
  have aux_sym_5406 : ∀ t : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2) ≠ 0 := fun t => by
    rw [cpow_def_of_ne_zero ha]; exact exp_ne_zero _
  have hd : Differentiable ℂ (fun t : ℂ => aux_sym_7919 hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) := by
    have h1 : Differentiable ℂ (fun t : ℂ => (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹) :=
      ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl ha)).inv aux_sym_5406
    exact (((complex_deriv_lem_117 hFE K).mul h1).mul (differentiable_Gammaℝ_inv.pow _)).mul
      (differentiable_Gammaℂ_inv.pow _)
  have hg : Differentiable ℂ (fun t : ℂ => t * Z t) := differentiable_id.mul h_step_38057
  have heq : (fun t : ℂ => aux_sym_7919 hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) =
      fun t : ℂ => t * Z t := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
      (fun z _ => hg.analyticAt z) (z₀ := 2)
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with t ht
    have ht' : 1 < t.re := ht
    have hR : Gammaℝ t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hC : Gammaℂ t ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by linarith))
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact exp_ne_zero _
    have hA := aux_sym_5406 t
    rw [complex_eq_lem_151 hFE K ht', h_step_1431 t ht', inv_pow, inv_pow]
    field_simp
  have key : ∀ t : ℂ, 0 < t.re → aux_sym_7919 hFE K t = 0 → t.re = 1 / 2 := by
    intro t ht h0
    have h2 : t * Z t = 0 := by
      have h3 := congrFun heq t
      rw [← h3, h0]
      simp
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      simp at ht
    exact h_step_46335 t ht ((mul_eq_zero.mp h2).resolve_left aux_sym_9449)
  rcases lt_or_ge 0 s.re with hs | hs
  · exact key s hs h
  · have h4 := key (1 - s) (by rw [sub_re, one_re]; linarith) (by rw [eq_of_complex_lem_531]; exact h)
    rw [sub_re, one_re] at h4
    linarith

end aux_sym_193

end AuxNs288
