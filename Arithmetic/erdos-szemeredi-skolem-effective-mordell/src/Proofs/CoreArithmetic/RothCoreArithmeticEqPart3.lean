import Proofs.CoreArithmetic.RothCoreArithmeticEq
import Proofs.CoreArithmetic.RothCoreArithmeticLe
import Proofs.CombinatoricsGraph.RothCombinatoricsGraphLt
import Proofs.CoreArithmetic.RothCoreArithmeticLePart3
import Proofs.CoreArithmetic.RothCoreArithmeticEqPart4
import Proofs.PolynomialRings.RothPolynomialRingsLt
import Proofs.ConvexMeasure.RothAbsMemPred46
import Proofs.ConvexMeasure.RothSum486
import Proofs.ConvexMeasure.RothPolySum14

namespace Arithmetic2.Roth

theorem core_arithmetic_eq_lem_10638 : IsMvpolyPolyEqPred60 :=
  matrix_linear_prop_lem_1986 convex_measure_exists_lem_344 core_arithmetic_eq_lem_2036 core_arithmetic_eq_lem_1346 combinatorics_graph_eq_lem_3232
    (core_arithmetic_eq_lem_9568 (polynomial_rings_le_lem_66 convex_measure_eq_lem_4062 prod_lt_lem_64)) polynomial_rings_eq_lem_1528 matrix_linear_eq_lem_8228 witt_subspace_eq_lem_2860 witt_subspace_eq_lem_1902 witt_subspace_mem_lem_320
    abs_eq_lem_806 mvpoly_poly_eq_lem_2324 witt_subspace_eq_lem_1166 matrix_linear_eq_lem_9356 mvpoly_poly_eq_lem_604 (witt_subspace_eq_lem_1424 witt_subspace_eq_lem_1166) witt_subspace_eq_lem_2646

theorem core_arithmetic_eq_lem_17020 : IsMvpolyPolyExistsPred38 ∧ IsMvpolyPolyExistsPred316 ∧ IsMvpolyPolyExistsPred326 ∧ IsPolynomialRingsExistsPred374 ∧ IsPolynomialRingsExistsPred30 :=
  polynomial_rings_prop_lem_680 core_arithmetic_eq_lem_17520 ConstantTuple.core_arithmetic_eq_lem_4202 core_arithmetic_eq_lem_10638 core_arithmetic_exists_lem_214 polynomial_rings_eq_lem_2218 core_arithmetic_eq_lem_19712 log_lt_lem_46 witt_subspace_eq_lem_882
    (polynomial_rings_eq_of_mvpoly_poly_lem_912 mvpoly_poly_eq_zero_lem_56) abs_eq_lem_580

theorem core_arithmetic_prop_lem_3650 {B : ℕ → ℕ} (hB : IsCardLePred14 B) :
    IsMvpolyPolyLePred22 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred14 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred8 (polynomialRingsDef_814 B) ∧ RidoutWith (polynomialRingsDef_788 (polynomialRingsDef_814 B)) ∧
      IsPolynomialRingsLePred164 (mvpolyPolyDef_1224 (polynomialRingsDef_814 B)) :=
  polynomial_rings_prop_lem_294 hB core_arithmetic_eq_lem_10638 core_arithmetic_exists_lem_214 polynomial_rings_eq_lem_2218 core_arithmetic_eq_lem_19712 log_lt_lem_46 witt_subspace_eq_lem_882
    (polynomial_rings_eq_of_mvpoly_poly_lem_912 mvpoly_poly_eq_zero_lem_56) abs_eq_lem_580

theorem core_arithmetic_eq_of_computable_lem_60 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B) : IsMvpolyPolyComputableExistsPred6 ∧ IsComputableExistsPred108 ∧ IsComputableExistsPred162 :=
  polynomial_rings_prop_of_computable_lem_12 hB artinGaloisDef_92 computable_eq_lem_1148 core_arithmetic_eq_lem_10638 core_arithmetic_exists_lem_214 polynomial_rings_eq_lem_2218 core_arithmetic_eq_lem_19712 log_lt_lem_46 witt_subspace_eq_lem_882
    (polynomial_rings_eq_of_mvpoly_poly_lem_912 mvpoly_poly_eq_zero_lem_56) abs_eq_lem_580

theorem core_arithmetic_prop_lem_2420 :
    IsMvpolyPolyLePred22 (polynomialRingsDef_814 E.constantZero) ∧ IsMvpolyPolyLePred14 (polynomialRingsDef_814 E.constantZero) ∧ IsMvpolyPolyLePred8 (polynomialRingsDef_814 E.constantZero) ∧ RidoutWith (polynomialRingsDef_788 (polynomialRingsDef_814 E.constantZero)) ∧
      IsPolynomialRingsLePred164 (mvpolyPolyDef_1224 (polynomialRingsDef_814 E.constantZero)) :=
  core_arithmetic_prop_lem_3650 core_arithmetic_eq_lem_1372

theorem core_arithmetic_eq_lem_19142 : IsMvpolyPolyComputableExistsPred6 ∧ IsComputableExistsPred108 ∧ IsComputableExistsPred162 := core_arithmetic_eq_of_computable_lem_60 core_arithmetic_eq_lem_1372 computable_eq_lem_724

end Arithmetic2.Roth
