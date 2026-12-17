module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix
open scoped MatrixGroups

theorem aux_lem_9181 : matrixZmodPrimeDef_23 := by
  intro p _ ρ g h φ
  funext x
  simp only [aux_sym_9481, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end aux_sym_5167.AuxNs105.aux_sym_66
