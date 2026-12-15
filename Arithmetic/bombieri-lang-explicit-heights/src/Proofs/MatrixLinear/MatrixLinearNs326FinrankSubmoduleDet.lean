module
public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

public section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open Matrix MvPolynomial

theorem finrank_submodule_det_eq_lem (hMul : MatrixStruct52) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (mvpolyPolyDef_306 A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (mvpolyPolyDef_306 B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (mvpolyPolyDef_306 (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem matrix_det_abs_eq_lem_4 : IsMatrixLinearEqPred1790 := by
  intro hMul h_step_hyp_42604 h_step_hyp_54214 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [h_step_hyp_42604 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, h_step_hyp_54214 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact finrank_submodule_det_eq_lem hMul A B hA hB

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
