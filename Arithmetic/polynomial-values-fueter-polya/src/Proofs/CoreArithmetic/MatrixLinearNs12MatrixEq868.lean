module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

theorem matrix_eq_lem_868 : IsMatrixPrimeZmodEqPred4 := by
  intro p _ ρ g h φ
  funext x
  simp only [matrixZmodDef_28, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Arithmetic2.Variants.MatrixLinearNs12
