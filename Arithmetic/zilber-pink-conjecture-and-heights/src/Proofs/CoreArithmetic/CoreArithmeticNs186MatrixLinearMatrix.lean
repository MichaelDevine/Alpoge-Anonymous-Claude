import Proofs.CoreArithmetic.CoreArithmeticNs1486MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs2946LinearRecurrenceEq
import Proofs.WittSubspace.CoreArithmeticNs2568WittSubspace900
import Proofs.CoreArithmetic.CoreArithmeticNs3164NormIntegralEq
import Proofs.CoreArithmetic.CombinatoricsGraphNs184ConvexMeasureGen
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs184CombinatoricsGraphIff
import Proofs.MatrixLinear.AbMatrixLinearEqPart2
import Proofs.MatrixLinear.CombinatoricsGraphNs184Set
import Proofs.MatrixLinear.MatrixLinearNs62MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs3380MatrixEq2668
import Proofs.MatrixLinear.MatrixLinearNs2498LinIndepLe
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs1282ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs2884ArtinGaloisEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2860ArtinGalois98
import Proofs.CoreArithmetic.MatrixLinearNs1282MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs2200ArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs2200MatrixLinearExists
import Proofs.ArtinGalois.MatrixLinearNs1520ArtinGaloisLe
import Proofs.MatrixLinear.MatrixLinearNs1520MvpolyPolyMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticEqPart2
import Proofs.ArtinGalois.MatrixLinearNs1858AbsEq54
import Proofs.ArtinGalois.PolynomialRingsNs402MatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs402CoreArithmeticNs1746
import Proofs.MatrixLinear.PolynomialRingsNs402Small
import Proofs.ArtinGalois.PolynomialRingsNs402SchemesCurvesStruct118
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearEqPart9
import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe164
import Proofs.MatrixLinear.CombinatoricsGraphNs12DerivExistsPred14
import Proofs.MatrixLinear.CombinatoricsGraphNs12CoreArithmeticNs4008
import Proofs.MatrixLinear.CombinatoricsGraphNs12ArtinGaloisLt
import Proofs.MatrixLinear.ArtinGaloisNs2456AbsSumMem
import Proofs.MatrixLinear.MatrixLinearNs856MatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2568SumMem1514
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearEqPart8
import Proofs.MatrixLinear.CoreArithmeticNs2568SubmoduleEqZero
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLe50
import Proofs.MatrixLinear.MatrixLinearNs600MvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs600MatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2568CardNeZero
import Proofs.CombinatoricsGraph.CoreArithmeticNs2568CombinatoricsGraphMatrix
import Proofs.MatrixLinear.CoreArithmeticNs2568GenMatrixLe124

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs186
open CoreArithmeticNs2568
theorem matrix_linear_prop_of_matrix_lem (_ : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (_ : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (_ : F.PolynomialRingsNs1912) (_ : E.IsMatrixLinearExistsPred252) (_ : IsLinearRecurrenceLePred2) (_ : artinGaloisDef_426) (_ : IsInjSumExistsPred10) (_ : IsCardExistsPred118) (_ : IsPolynomialRingsExistsPred204) (_ : IsPolyLogSuppNeZeroPred) {S : WittSubspaceNs1120}
    (_ : CoreArithmeticNs3740.IsLogCardExistsPred10 S) : IsPolynomialRingsLePred174 := by
  have := matrix_linear_eq_lem_3164; have := linear_recurrence_eq_lem_24; have := matrix_linear_eq_lem_12698; have := matrix_linear_eq_lem_12740; have := matrix_linear_eq_lem_6636; have := matrix_linear_eq_lem_8156; have := prime_eq_lem_270
  have := matrix_linear_eq_lem_4514; have := combinatorics_graph_lt_lem_198; have := matrix_linear_eq_lem_6190; have := matrix_linear_eq_lem_7276; have := polynomial_rings_eq_lem_372; have := combinatorics_graph_eq_lem_192
  have := PolynomialRingsNs402.artin_galois_eq_lem_918; have := PolynomialRingsNs402.artin_galois_eq_lem_2298; have := PolynomialRingsNs402.artin_galois_exists_lem_586; have := PolynomialRingsNs402.ncard_eq_lem_8; have := PolynomialRingsNs402.artin_galois_exists_lem_598; have := PolynomialRingsNs402.IsSubmoduleIffPred; have := PolynomialRingsNs402.mvpolyPolyMvpolyDef_106
  have := CombinatoricsGraphNs184.card_eq_lem_106; have := CombinatoricsGraphNs184.set; have := MatrixLinearNs2860.convexMeasureDef_2; have := MatrixLinearNs62.det_eq_lem_142; have := MatrixLinearNs1858.artin_galois_eq_lem_4962
  have : IsMatrixExistsPred16 := by apply matrix_linear_eq_lem_7678 <;> with_reducible assumption
  have : MatrixLinearStruct122 := by apply MatrixLinearNs600.artin_galois_eq_lem_4852 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred96 := by apply MatrixLinearNs600.matrix_linear_eq_lem_5958 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred354 := by apply matrix_linear_eq_lem_5564 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred396 := by apply matrix_linear_eq_lem_6550 <;> with_reducible assumption
  have : CoreArithmeticNs2568.IsMvpolyPolyExistsPred266 := by apply matrix_linear_eq_lem_1868 <;> with_reducible assumption
  have : MatrixLinearNs1186 := by apply CombinatoricsGraphNs12.matrix_linear_prop_of_mvpoly_poly_lem_2 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred400 := by apply CombinatoricsGraphNs12.matrix_linear_eq_lem_8402 <;> with_reducible assumption
  have : IsMvpolyPolyDerivIffPred2 := by apply CombinatoricsGraphNs12.matrix_linear_eq_of_mvpoly_poly_lem_274 <;> with_reducible assumption
  have : IsSubmoduleAbsExistsPred60 := by apply ArtinGaloisNs2456.IsSuppAbsLePred <;> with_reducible assumption
  have : IsArtinGaloisExistsPred156 := by apply MatrixLinearNs856.surj_iff_lem_2 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred562 := by apply ArtinGaloisNs2946.mvpoly_poly_ideal_mem_lem_34 <;> with_reducible assumption
  have : IsCoreArithmeticExistsPred42 := by apply witt_subspace_eq_lem_632 <;> with_reducible assumption
  have : CoreArithmeticNs1770 := by apply CombinatoricsGraphNs184.artin_galois_exists_lem_670 <;> with_reducible assumption
  have : MatrixLinearStruct202 := by apply CombinatoricsGraphNs184.tac_step_26 <;> with_reducible assumption
  have : IsCardAbsExistsPred6 := by apply Ab.matrix_linear_eq_lem_414 <;> with_reducible assumption
  have : IsAbsProdExistsPred10 := by apply CombinatoricsGraphNs184.combinatorics_graph_eq_lem_610 <;> with_reducible assumption
  have : IsDiscrFinrankExistsPred2 := by apply MatrixLinearNs1282.matrix_linear_eq_lem_10632 <;> with_reducible assumption
  have : PolynomialRingsStruct412 := by apply MatrixLinearNs1282.artin_galois_eq_lem_6736 <;> with_reducible assumption
  have : normSumDef_14 := by apply ArtinGaloisNs2884.artin_galois_eq_lem_1714 <;> with_reducible assumption
  have : IsFinrankExistsPred100 := by apply CoreArithmeticNs3164.core_arithmetic_eq_lem_6578 <;> with_reducible assumption
  have : IsMatrixLinearMemPred82 := by apply MatrixLinearNs1282.zmodZmodDef_76 <;> with_reducible assumption
  have : IsMatrixLinearExistsPred246 := by apply CoreArithmeticNs3380.core_arithmetic_eq_lem_25080 <;> with_reducible assumption
  have : IsMatrixLinearMemPred72 := by apply MatrixLinearNs2200.matrix_linear_eq_lem_5310 <;> with_reducible assumption
  have : matrix_linear_exists_lem_1118 := by apply MatrixLinearNs2200.polynomialRingsDef_692 <;> with_reducible assumption
  have : MatrixLinearNs1958 := by apply MatrixLinearNs1520.artin_galois_le_lem_2234 <;> with_reducible assumption
  have : CurveReduction := by apply MatrixLinearNs1520.matrix_linear_eq_of_mvpoly_poly_lem_4 <;> with_reducible assumption
  have : IsMatrixLinearEventuallyPred32 := by apply MatrixLinearNs2498.mvpoly_poly_ideal_mem_lem_2 <;> with_reducible assumption
  apply CoreArithmeticNs1486.artin_galois_eq_lem_7144 S <;> with_reducible assumption
end PureShimura.PolynomialRingsNs606.CoreArithmeticNs186
