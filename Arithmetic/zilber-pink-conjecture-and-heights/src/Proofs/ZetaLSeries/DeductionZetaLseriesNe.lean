import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionDiscrDiffAbs

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K]

private lemma zeta_lseries_ne_zero_lem_4 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma discr_abs_ne_zero_lem (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem dedekind_zeta_eq_lem_6 {s : ℂ} (hs : 1 < s.re) :
    zetaLseriesDef hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := zeta_lseries_ne_zero_lem_4 hpos
  have c1 := discr_abs_ne_zero_lem K (s / 2)
  have h_ne_zero_hyp_1338 : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have h_ne_zero_hyp_58 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [zeta_lseries_eq_lem_14 hFE K hs0, discrAbsDef_2, ZetaLSeriesNs2.dedekind_zeta_discr_abs_eq_lem hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem zeta_lseries_iff_lem {s : ℂ} (hs : 0 < s.re) :
    discrAbsDef_2 hFE K s = 0 ↔ ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := zeta_lseries_ne_zero_lem_4 hs
  have c1 := discr_abs_ne_zero_lem K (-s / 2)
  rw [discrAbsDef_2]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end SchemeSetting

end Deduction
