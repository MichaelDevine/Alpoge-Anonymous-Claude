module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

theorem polynomial_rings_ne_zero_lem_288 : NatDegStruct36 := by
  intro F _ _ g a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  simp only [Arithmetic2.WittSubspaceNs82.coeffSumDef_4, mvpolyPolyCoeffDef_26, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have deriv_coeff_nat_deg_le_lem_6 : (b : F) ^ (g.natDegree + 1) = b * b ^ (g.natDegree - i) * b ^ i := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [Algebra.smul_def, div_pow, deriv_coeff_nat_deg_le_lem_6]
  field_simp

end Arithmetic2.LinearRecurrenceNs154
