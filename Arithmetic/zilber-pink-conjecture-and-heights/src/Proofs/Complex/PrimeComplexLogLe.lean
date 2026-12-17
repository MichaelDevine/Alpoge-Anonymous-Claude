import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Complex.ComplexLogSum
import Proofs.Measure.MeasureIntegralPrime13
import Proofs.Complex.ComplexExpLogLe
import Proofs.Integration.IntegralPrimeComplexLe

namespace AuxNs288
namespace AuxNs1312

open Complex

theorem log_finset_le_of_prime_lem_2 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (aux_sym_4153 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (aux_sym_6233 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_step_53302 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logDef_135 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - aux_sym_7591 x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact log_finset_le_of_prime_lem_3 a b l n hl hn ha ha0 aux_sym_4153 hb aux_sym_6233 h_step_53302 x hx h
  · have h_step_17156 : (16 : ℝ) ≤ x := by linarith
    exact (finset_sum_le_of_prime_lem_6                     a b l n hl hn ha ha0 aux_sym_4153 hb aux_sym_6233 h_step_53302 hψ x h_step_17156).trans
      (log_le_lem_432 l                       n x hl hn h.le)

end AuxNs1312
end AuxNs288
