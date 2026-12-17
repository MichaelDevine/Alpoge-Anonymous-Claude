module
public import Proofs.MvPolynomial.MvpolyMatrixDet161

public section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open Matrix MvPolynomial

theorem of_matrix_lem_140 (hMul : matrixDef_172) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (auxDef_2944 A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (auxDef_2944 B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (auxDef_2944 (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem aux_lem_22475 : auxDef_12721 := by
  intro hMul h_step_37608 h_step_47995 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [h_step_37608 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, h_step_47995 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact of_matrix_lem_140 hMul A B hA hB

end aux_sym_5167.AuxNs3151.AuxNs963
