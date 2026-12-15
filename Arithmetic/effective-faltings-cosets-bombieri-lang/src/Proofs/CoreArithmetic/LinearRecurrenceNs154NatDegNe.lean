module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CoreArithmeticNs2832

theorem nat_deg_ne_zero_lem_38 (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem core_arithmetic_ne_zero_lem_558 {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end CoreArithmeticNs2832

open CoreArithmeticNs2832 in
theorem nat_deg_eq_zero_lem_8 : CoreArithmeticNs2832 := by
  intro f S
  unfold polynomialRingsDef_652
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => core_arithmetic_ne_zero_lem_558 hf s)]
    simp only [nat_deg_ne_zero_lem_38, Finset.sum_const, smul_eq_mul]

end Arithmetic2.LinearRecurrenceNs154
