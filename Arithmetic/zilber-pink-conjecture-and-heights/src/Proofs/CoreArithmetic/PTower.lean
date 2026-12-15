import Proofs.CoreArithmetic.PAbsEq1346
import Proofs.ArtinGalois.PMatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P


theorem tower (matrixLinearDef_1292 : IsFinrankEqPred26) (matrixDef_726 : cardSumZmodDef) (ge : PolynomialRingsNs1888) (ja : MvpolyPolyMatrixStruct36) (le : CoreArithmeticNs2850) (pb : LinIndepPrimeProdStruct) (norm_sum_eq_lem_28 : MatrixLinearNs2598) :
    AbsStruct34 ∧ IsMatrixLinearEqPred1446 ∧ IsArtinGaloisEqPred1272 ∧ LinIndepAbsStruct ∧ MatrixLinearNs1980 ∧ IsMatrixLinearExistsPred316 ∧ IsPolynomialRingsNeZeroPred12 ∧ IsPolyDiffExistsPred ∧ IsMatrixLinearExistsPred74 ∧ IsSubmoduleAbsExistsPred60 :=
  have a := inj ge
  have b := matrix_linear_eq_lem_220 matrixLinearDef_1292 matrixDef_726 ge ja le
  have c := matrix_linear_eq_lem_9094 ja pb
  have d := matrix_linear_exists_of_poly_lem c pb (artin_galois_prop_of_mvpoly_poly_lem_186 c norm_sum_eq_lem_28)
  ⟨a, val_mem_lem a, b, matrixDef_8 matrixDef_726 le, IsPolynomialRingsExistsPred10 matrixDef_726 le b (matrixDef_8 matrixDef_726 le), c, artin_galois_prop_of_mvpoly_poly_lem_186 c norm_sum_eq_lem_28, d, core_arithmetic_eq_lem_9282 a (val_mem_lem a) c, IsSuppAbsLePred a (val_mem_lem a) (core_arithmetic_eq_lem_9282 a (val_mem_lem a) c) d⟩

end PureShimura.SchemesCurvesNs.P
