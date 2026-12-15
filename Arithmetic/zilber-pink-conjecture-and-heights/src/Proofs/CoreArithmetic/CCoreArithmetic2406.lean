import Proofs.CoreArithmetic.CCoreArithmetic318
import Proofs.MatrixLinear.ScMatrixLinear2072
import Proofs.MatrixLinear.ArtinGaloisNs674MatrixLinearMem
import Proofs.SchemesCurves.TSubmoduleSurjEq
import Proofs.CoreArithmetic.ScCoreArithmetic2226

set_option autoImplicit false
namespace MixedShimura.C
open PureShimura

theorem core_arithmetic_prop_lem_2406 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (core_arithmetic_eq_lem_11252 : IsCompactClosedAbsExistsPred) (absDef_436 : MeasurableExpNormStruct) (artin_galois_exists_lem_240 : IsLogNcardNormLePred)
    (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (polynomial_rings_lt_lem_158 : IsMvpolyPolyMatrixExistsPred34) (emb : IsComplexAnalyticExistsPred32) (dom : MatrixLinearNs1186) (aut : IsArtinGaloisExistsPred448) (matrix_linear_eq_lem_5780 : IsComplexAnalyticIffPred12) (grp : IsMatrixLinearExistsPred648) (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (mod : IsArtinGaloisIffPred40) (alg : IsMatrixLinearEqPred1630)
    (S : WittSubspaceNs1120) (sp : IsArtinGaloisExistsPred122 S) (polynomial_rings_eq_lem_4492 : IsArtinGaloisEqPred502 S) (zp : ZilberPink) : IsFinrankMemPred2 ∧ IsCardExistsPred64 ∧ IsMatrixLinearEqZeroPred46 :=
  core_arithmetic_prop_lem_318 a x y poly_exists_lem_24 l1 polynomial_rings_lt_lem_158 emb dom aut matrix_linear_eq_lem_5780 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 mod alg (ArtinGaloisNs674.matrix_linear_eq_lem_3804 a)
    (Sc.matrix_linear_prop_lem_2072 a x (ConvexMeasureNs386.surjDef_24 a) convex_measure_eq_lem_2560 poly_exists_lem_24 core_arithmetic_eq_lem_11252 core_arithmetic_eq_lem_23704 alg aut grp (MatrixLinearNs2150.den a x aut) (MatrixLinearNs2150.polynomial_rings_eq_lem_3638 a x aut) (MatrixLinearNs2150.matrix_linear_mem_lem_2748 a aut) matrix_linear_eq_lem_5780 emb) S
    (T.schemes_curves_eq_lem_148 a x y sqrtNormIntegralDef poly_exists_lem_24 l1 core_arithmetic_le_lem_1308 absDef_436 artin_galois_exists_lem_240 mod core_arithmetic_eq_lem_23704 alg polynomial_rings_lt_lem_158 S sp polynomial_rings_eq_lem_4492) zp

end MixedShimura.C
