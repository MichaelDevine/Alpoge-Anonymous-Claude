module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

theorem mvpoly_poly_matrix_eq_lem_56 : IsLinearRecurrenceEqPred188 := by
  intro g a b
  simp only [Arithmetic2.WittSubspaceNs82.coeffSumDef_4, zmodZmodDef_22, Corollaries.coeffNatDegSumDef_18, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end Arithmetic2.LinearRecurrenceNs154
