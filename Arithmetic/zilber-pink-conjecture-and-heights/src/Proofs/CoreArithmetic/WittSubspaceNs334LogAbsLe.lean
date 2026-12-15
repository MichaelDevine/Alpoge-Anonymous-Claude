import Proofs.CoreArithmetic.CoreArithmeticUnitPart8

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs3648

theorem log_abs_le_lem_138 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end CoreArithmeticNs3648

theorem core_arithmetic_eq_lem_15242 (artinGaloisDef_1432 : CoreArithmeticNs2226.IsLogPrimeSumLePred6) : CoreArithmeticNs3648 := by
  intro A k E e he hR
  have h := artinGaloisDef_1432 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := CoreArithmeticNs3648.log_abs_le_lem_138 E.H E.PolynomialRingsNs1248 hR
  have hsq : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
