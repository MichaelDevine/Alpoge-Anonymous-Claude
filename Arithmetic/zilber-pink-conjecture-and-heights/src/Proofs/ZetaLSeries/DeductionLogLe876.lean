import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLogEq200

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private theorem log_le_lem_876 (y : ℝ) (hy : 0 < y) :
    (Complex.digamma (y : ℂ)).re ≤ Real.log y := by
  have hnp : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    simp at h'
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (y : ℂ)) (y : ℂ) :=
    (Complex.differentiableAt_Gamma _ hnp).hasDerivAt
  have hdr : HasDerivAt Real.Gamma (deriv Complex.Gamma (y : ℂ)).re y := by
    have h1 := hdc.real_of_complex
    simpa [Complex.Gamma_ofReal] using h1
  have hG : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have diff_on_diff_exists_lem_8 : HasDerivAt (Real.log ∘ Real.Gamma)
      ((deriv Complex.Gamma (y : ℂ)).re / Real.Gamma y) y := hdr.log hG.ne'
  have core_arithmetic_eq_of_has_deriv_lem_2 : (Complex.digamma (y : ℂ)).re = (deriv Complex.Gamma (y : ℂ)).re / Real.Gamma y := by
    rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  have hc := Real.convexOn_log_Gamma
  have key := hc.deriv_le_slope (show y ∈ Set.Ioi (0 : ℝ) from hy)
    (show y + 1 ∈ Set.Ioi (0 : ℝ) from by simp only [Set.mem_Ioi]; linarith)
    (by linarith) diff_on_diff_exists_lem_8.differentiableAt
  rw [diff_on_diff_exists_lem_8.deriv, slope_def_field, show y + 1 - y = (1 : ℝ) by ring, div_one] at key
  have hrec : (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
    simp only [Function.comp_apply, Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' hG.ne',
      add_comm]
  rw [hrec, add_sub_cancel_left] at key
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  exact key

theorem log_le_lem_1596 (σ : ℝ) (hσ : 0 < σ) :
    (logDeriv Gammaℝ (σ : ℂ)).re ≤ Real.log (σ / (2 * Real.pi)) / 2 := by
  have hs : 0 < ((σ : ℂ)).re := by simpa using hσ
  rw [Core.ConvexMeasureNs46.log_eq_lem_200 _ hs]
  have h2 : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  have hk := log_le_lem_876 (σ / 2) (by positivity)
  have core_arithmetic_eq_of_has_deriv_lem_2 : (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma ((σ / 2 : ℝ) : ℂ) / 2).re
      = -Real.log Real.pi / 2 + (Complex.digamma ((σ / 2 : ℝ) : ℂ)).re / 2 := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.ofReal_re]
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  have hl : Real.log (σ / (2 * Real.pi)) = Real.log (σ / 2) - Real.log Real.pi := by
    rw [show σ / (2 * Real.pi) = (σ / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
  rw [hl]
  linarith

end ConvexMeasureNs364
end Deduction
