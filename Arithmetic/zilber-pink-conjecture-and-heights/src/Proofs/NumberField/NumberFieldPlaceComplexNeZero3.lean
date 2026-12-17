import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceFinrank81

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K]

private lemma complex_ne_zero_lem_25 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma complex_ne_zero_of_number_field_lem (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem eq_of_complex_lem_628 {s : ℂ} (hs : 1 < s.re) :
    numberFieldComplexDef hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := complex_ne_zero_lem_25 hpos
  have c1 := complex_ne_zero_of_number_field_lem K (s / 2)
  have h_step_37204 : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have h_step_1675 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [eq_of_complex_lem_165 hFE K hs0, numberFieldComplexDef_4, aux_sym_193.complex_eq_lem_151 hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem iff_of_complex_lem_43 {s : ℂ} (hs : 0 < s.re) :
    numberFieldComplexDef_4 hFE K s = 0 ↔ aux_sym_193.aux_sym_7919 hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := complex_ne_zero_lem_25 hs
  have c1 := complex_ne_zero_of_number_field_lem K (-s / 2)
  rw [numberFieldComplexDef_4]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end aux_sym_956

end AuxNs288
