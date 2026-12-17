import Mathlib
import Proofs.Calculus.ComplexDerivTendstoEq3

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem aux_sym_1858 {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  have aux_sym_5417 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h_step_24673 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h_step_24673,
    Real.norm_of_nonneg aux_sym_5417]
  calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n
      ≤ 1 * Real.log n / Real.log n := by
        gcongr
        exact χ.norm_le_one n
    _ ≤ 1 := by rw [one_mul]; exact div_self_le_one _

theorem aux_sym_5708 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s =
      exp (LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, DirichletCharacter.LSeries_eq_exp_LSeries χ hs]

end aux_sym_956

end AuxNs288
