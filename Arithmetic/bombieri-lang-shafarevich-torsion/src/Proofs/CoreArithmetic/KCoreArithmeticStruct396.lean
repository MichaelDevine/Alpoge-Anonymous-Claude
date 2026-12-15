import Proofs.MatrixLinear.KDefsLogSumAbs

namespace ProjectiveVarieties.K

structure CoreArithmeticStruct396 : Prop where
  loc : Local2
  val_fld_6200 : MatrixDetProdStruct12
  val_fld_4634 : Local2 → IsLinIndepSubmoduleMatrixExistsPred4
  val_fld_3432 : SubmoduleStruct2
  extend : Local2 → IsLinIndepSubmoduleMatrixExistsPred4 → SubmoduleStruct2 → CoreArithmeticNs144
  card_exists_lem_20 : SumStruct110
  matrixDef_882 : MatrixDetProdStruct12 → SumStruct110 → MatrixDetSumStruct16
  det_sum_exists_of_matrix_lem : MatrixLinearCoverNs
  val_fld_4986 : MatrixDetProdStruct12 → MatrixLinearCoverNs → IsMvpolyPolyMatrixExistsPred42
  val_fld_1454 : MvpolyPolyMatrixStruct44
  invariant : MatrixDetProdStruct12 → IsMvpolyPolyMatrixExistsPred42 → MvpolyPolyMatrixStruct44 → ArtinGaloisNs10
  val_fld_60 : Local2 → MatrixDetProdStruct12 → IsLinIndepSubmoduleMatrixExistsPred4 → IsMvpolyPolyMatrixNeZeroPred18
  tensor : MatrixDetProdStruct12 → CoreArithmeticNs144 → MatrixDetSumStruct16 → ArtinGaloisNs10 → IsMvpolyPolyMatrixNeZeroPred18 → WittSubspaceNs34
  split : Local2 → IsLinIndepSubmoduleMatrixExistsPred4 → SubmoduleStruct2 → MatrixLinearNs30

structure PolynomialRingsLinearNs : Prop where
  loc : Local2
  val_fld_6200 : MatrixDetProdStruct12
  val_fld_4634 : IsLinIndepSubmoduleMatrixExistsPred4
  tensor : WittSubspaceNs34
  split : MatrixLinearNs30

theorem core_arithmetic_eq_lem_1326 (q : CoreArithmeticStruct396) : PolynomialRingsLinearNs :=
  have h_step_hyp_26900 := q.loc
  have h_eq_hyp_6698 := q.val_fld_6200
  have h_eq_hyp_6992 := q.val_fld_4634 h_step_hyp_26900
  have h_eq_hyp_7274 := q.val_fld_3432
  have h_step_hyp_31278 := q.extend h_step_hyp_26900 h_eq_hyp_6992 h_eq_hyp_7274
  have h_eq_hyp_216 := q.card_exists_lem_20
  have h_eq_hyp_9366 := q.matrixDef_882 h_eq_hyp_6698 h_eq_hyp_216
  have h_eq_hyp_8956 := q.det_sum_exists_of_matrix_lem
  have h_eq_hyp_968 := q.val_fld_4986 h_eq_hyp_6698 h_eq_hyp_8956
  have h_eq_hyp_6722 := q.val_fld_1454
  have h_eq_hyp_3420 := q.invariant h_eq_hyp_6698 h_eq_hyp_968 h_eq_hyp_6722
  have h_eq_hyp_1820 := q.val_fld_60 h_step_hyp_26900 h_eq_hyp_6698 h_eq_hyp_6992
  have h_eq_hyp_7108 := q.tensor h_eq_hyp_6698 h_step_hyp_31278 h_eq_hyp_9366 h_eq_hyp_3420 h_eq_hyp_1820
  have h_eq_hyp_244 := q.split h_step_hyp_26900 h_eq_hyp_6992 h_eq_hyp_7274
  ⟨h_step_hyp_26900, h_eq_hyp_6698, h_eq_hyp_6992, h_eq_hyp_7108, h_eq_hyp_244⟩

end ProjectiveVarieties.K
