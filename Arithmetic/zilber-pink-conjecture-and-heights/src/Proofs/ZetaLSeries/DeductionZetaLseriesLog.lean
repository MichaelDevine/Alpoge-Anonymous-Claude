import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionSum418
import Proofs.ConvexMeasure.DeductionContIntegrableLog
import Proofs.CoreArithmetic.DeductionCoreArithmetic3022
import Proofs.ZetaLSeries.DeductionAbsSumLe

namespace Deduction
namespace ConvexMeasureNs364

open Complex

theorem zeta_lseries_prop_of_log_prime_lem (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (polynomial_rings_lt_lem_106 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (abelian_heights_eq_lem_1782 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_step_hyp_60220 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logDef_72 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - MatrixLinearNs1928 x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact abs_sum_le_of_log_prime_lem a b l n hl hn ha ha0 polynomial_rings_lt_lem_106 hb abelian_heights_eq_lem_1782 h_step_hyp_60220 x hx h
  · have h_norm_lt_hyp_22 : (16 : ℝ) ≤ x := by linarith
    exact (convex_measure_prop_of_log_prime_lem_10                     a b l n hl hn ha ha0 polynomial_rings_lt_lem_106 hb abelian_heights_eq_lem_1782 h_step_hyp_60220 hψ x h_norm_lt_hyp_22).trans
      (log_le_lem_824 l                       n x hl hn h.le)

end ConvexMeasureNs364
end Deduction
