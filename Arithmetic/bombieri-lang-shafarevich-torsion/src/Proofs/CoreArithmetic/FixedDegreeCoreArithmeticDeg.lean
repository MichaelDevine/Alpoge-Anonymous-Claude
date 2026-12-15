import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_of_deg_lem_2 (chain : SubmoduleStruct22) (mono : MatrixLinearNs1548) (witt_matrix_sum_eq_lem : IsPrimeEqPred118)
    (change : MatrixLinearNs532) (weight : PolynomialRingsNs1490) (degree : CoreArithmeticNs1162) (convexMeasureDef_208 : IsPrimeLePred114)
    (witt_subspace_exists_lem_72 : WittSubspaceNs1110) (h_step_hyp_45584 : MatrixLinearNs2252) (top : WittSubspaceNs326) (matrixDef_68 : WittSubspaceNs978)
    (defect : WittSubspaceNs110) (wittSubspaceDef_534 : WittSubspaceNs1042) (inverse : IsWittSubspaceEqPred568) (core_arithmetic_eq_lem_18102 : WittSubspaceNs1146)
    (shift : MatrixLinearNs560) (step : WittSubspaceNs852) (core_arithmetic_prop_lem_1624 : WittSubspaceNs458) (tac_step_30 : WittSubspaceSpacesNs) :
    IsWittSubspaceEqPred206 := by
  intro span linear mvpolyPolyDef_1390 normal artin_galois_eq_lem_7100 IsPolynomialRingsLePred192 G hG
  have inv := inverse span
  exact tac_step_30 chain span weight witt_subspace_exists_lem_72 h_step_hyp_45584 degree
    (step span mvpolyPolyDef_1390 weight (top span normal mono weight h_step_hyp_45584)
      (wittSubspaceDef_534 span linear mvpolyPolyDef_1390 IsPolynomialRingsLePred192 weight (matrixDef_68 span artin_galois_eq_lem_7100 convexMeasureDef_208 weight)
        (defect span linear change))
      (core_arithmetic_eq_lem_18102 span linear change inv))
    (shift span linear witt_matrix_sum_eq_lem weight inv) G (core_arithmetic_prop_lem_1624 span degree G hG)

end Arithmetic2.FixedDegree
