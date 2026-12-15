import Proofs.CoreArithmetic.SharpFormCoreArithmeticStruct526
import Proofs.CoreArithmetic.OneCoreArithmeticLe
import Proofs.WittSubspace.WittSubspaceNs360LogSuppSum
import Proofs.WittSubspace.MatrixLinearNs12PadicNormSum
import Proofs.MatrixLinear.SystemKernelMatrixLinear1336
import Proofs.MatrixLinear.MatrixLinearNs590NormExists116
import Proofs.WittSubspace.CombinatoricsGraphNs40WittSubspaceEq
import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
import Proofs.SchemesCurves.CoreArithmeticNs144SchemesCurvesEq
import Proofs.PolynomialRings.PolynomialRingsNs14PolynomialRingsEq

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322

theorem core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526 :=
  have s := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  { card_le_lem_860 := MatrixLinearNs12.prime_abs_eq_lem
    short := MatrixLinearNs12.det_eq_lem_260 MatrixLinearNs12.matrix_linear_eq_lem_6516 MatrixLinearNs12.prime_eq_lem_2
    bracket := MatrixLinearNs12.matrix_linear_eq_lem_3734
    mvpolyPolyDef_368 := MatrixLinearNs12.matrix_linear_eq_lem_6236 MatrixLinearNs12.matrix_linear_eq_lem_3734
    core_arithmetic_eq_lem_14346 := MatrixLinearNs2526.core_arithmetic_eq_lem_3742
    ext := MatrixLinearNs2526.artin_galois_eq_lem_1400
    closure := CoreArithmeticNs144.schemes_curves_eq_lem_698
    lift := MatrixLinearNs768.PolynomialRingsNs14.core_arithmetic_eq_lem_5062
    cut := MatrixLinearNs768.PolynomialRingsNs14.polynomial_rings_eq_lem_2628
    coreArithmeticDef_1626 := core_arithmetic_eq_lem_16344
    parameters := fun a => core_arithmetic_eq_lem_9884 s a 0
    factor := fun a => s.factor a _ _ (core_arithmetic_eq_lem_17012 (i := 1) (j := 2) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.root 0)
      (core_arithmetic_eq_lem_11902 s a s.height 0)
    convexMeasureDef_208 := One.core_arithmetic_eq_lem_22456 }

end Arithmetic2.V.SharpForm
