import Mathlib
import Proofs.ZetaLSeries.DeductionLseriesDerivLog

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem lseries_log_prop_lem {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h_le_hyp_6862 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h_le_hyp_6862,
    Real.norm_of_nonneg diff_on_diff_exists_lem_8]
  calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n
      ≤ 1 * Real.log n / Real.log n := by
        gcongr
        exact χ.norm_le_one n
    _ ≤ 1 := by rw [one_mul]; exact div_self_le_one _

theorem lseries_log_eq_lem {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s =
      exp (LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, DirichletCharacter.LSeries_eq_exp_LSeries χ hs]

end SchemeSetting

end Deduction
