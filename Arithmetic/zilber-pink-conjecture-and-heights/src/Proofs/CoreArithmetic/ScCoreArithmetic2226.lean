import Proofs.MatrixLinear.ScProdNeZero
import Proofs.CoreArithmetic.ConvexMeasureNs386Surj24
import Proofs.CoreArithmetic.MatrixLinearNs2150Den

set_option autoImplicit false
namespace MixedShimura.Sc
theorem core_arithmetic_prop_lem_2226 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (gp : IsMatrixLinearExistsPred648) :
    IsComplexAnalyticIffPred12 → IsComplexAnalyticExistsPred32 → MatrixLinearNs1186 → IsComplexAnalyticEqPred336 := matrix_linear_eq_lem_11734 a y (ConvexMeasureNs386.surjDef_24 a) d t lc core_arithmetic_eq_lem_23704 al artinGaloisDef_260 gp (MatrixLinearNs2150.den a y artinGaloisDef_260) (MatrixLinearNs2150.polynomial_rings_eq_lem_3638 a y artinGaloisDef_260) (MatrixLinearNs2150.matrix_linear_mem_lem_2748 a artinGaloisDef_260)
end MixedShimura.Sc
