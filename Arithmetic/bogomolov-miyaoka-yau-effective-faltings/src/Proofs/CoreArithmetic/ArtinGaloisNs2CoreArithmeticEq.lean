import Proofs.ArtinGalois.ArtinGaloisNs2Conj
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs2Card18
import Proofs.ArtinGalois.ArtinGaloisNs2Le50
import Proofs.MatrixLinear.ArtinGaloisNs2AbsNeZero
import Proofs.ArtinGalois.ArtinGaloisNs2MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs2MvpolyPolyIdeal
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart5
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisNePart2
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisMemPart2
import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticEventually
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart10
import Proofs.MatrixLinear.MatrixLinearNs2910SumLe752
import Proofs.MatrixLinear.ArtinGaloisNs2TransportArtinGaloisStruct152
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart6
import Proofs.CoreArithmetic.ArtinGaloisNs2LocalLogEqZero
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs666MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs490PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2IdealAbsExists
import Proofs.ArtinGalois.ArtinGaloisNs2Shift
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisMem
import Proofs.MatrixLinear.ArtinGaloisNs2SumEq1242
import Proofs.ArtinGalois.ArtinGaloisNs2RingEqZero10
import Proofs.CoreArithmetic.ArtinGaloisNs2CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2732MatrixLinear942
import Proofs.MatrixLinear.ArtinGaloisNs2ConvexMeasureEq
import Proofs.ArtinGalois.ArtinGaloisNs1288NormEq
import Proofs.ArtinGalois.ArtinGaloisNs2SchemesCurvesNs170
import Proofs.MatrixLinear.ArtinGaloisNs2LogIff14
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart8
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisIff
import Proofs.MatrixLinear.ConvexMeasureNs30AbsEqZero
import Proofs.MatrixLinear.ArtinGaloisNs2TensorLiouvilleEq
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGalois1596
import Proofs.ArtinGalois.ArtinGaloisNs2MvpolyPolyTot
import Proofs.MatrixLinear.MatrixLinearNs2346MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs2DetEq342
import Proofs.MatrixLinear.ArtinGaloisNs2Sum580
import Proofs.MatrixLinear.MatrixLinearLocalNs2LocalMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2TensorLiouvilleEq
import Proofs.ArtinGalois.ArtinGaloisNs960SubmoduleMem50
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart4
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisEqPart7
import Proofs.ArtinGalois.ArtinGaloisNs1314CoreArithmeticNs14

namespace Arithmetic2.Parshin.ArtinGaloisNs2

theorem core_arithmetic_eq_lem_15082 (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) (schemesCurvesDef_666 : MatrixLinearNs1334.LinIndepProdStruct) : ArtinGaloisNs1314.CoreArithmeticNs14 :=
  have det_eq_lem_342 := matrix_linear_eq_lem_5836 k
  have absDef_436 := artin_galois_eq_lem_156 k abs_exists_lem_148
  have keep := artin_galois_le_lem_2190 k abs_exists_lem_148
  have can := artin_galois_eq_lem_9072 k abs_exists_lem_148
  have matrix_eq_of_mvpoly_poly_lem_14 := matrix_linear_eq_lem_4924 k
  have core_arithmetic_eq_lem_8186 := artin_galois_eq_lem_7914 k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14
  have convex_measure_eq_lem_7024 := artin_galois_eq_lem_3336 k abs_exists_lem_148 can (matrix_linear_eq_lem_3174 k abs_exists_lem_148) matrix_eq_of_mvpoly_poly_lem_14 core_arithmetic_eq_lem_8186
  { k := k, abs_exists_lem_148 := abs_exists_lem_148, gen := artin_galois_eq_lem_8378, val_fld_3374 := matrix_linear_eq_lem_2404 k, val_fld_3662 := matrix_linear_eq_lem_9530 k, IsLogPrimeEqPred := matrix_linear_eq_lem_522 k
    flags := matrix_linear_eq_lem_3578 k (matrix_linear_eq_lem_12272 k (matrix_linear_eq_lem_522 k)) (matrix_linear_eq_lem_5104 k) (matrix_linear_eq_lem_9844 k abs_exists_lem_148 det_eq_lem_342), det_eq_lem_342 := det_eq_lem_342
    core_arithmetic_eq_lem_6186 := matrix_linear_eq_lem_6462 k abs_exists_lem_148, val_fld_2028 := artin_galois_eq_lem_10444 k abs_exists_lem_148 artin_galois_eq_lem_8378
    thin := artin_galois_eq_lem_6486 k abs_exists_lem_148 artin_galois_eq_lem_8378 (matrix_linear_eq_lem_2904 schemesCurvesDef_666 artin_galois_eq_lem_4108 matrix_linear_eq_lem_7636), flag := matrix_linear_eq_lem_11622 k abs_exists_lem_148 artin_galois_eq_lem_8378
    val_fld_134 := matrix_linear_eq_lem_12504 k abs_exists_lem_148 artin_galois_eq_lem_8378, twist := absDef_436, val_fld_116 := can, mean := artin_galois_eq_lem_6752 k abs_exists_lem_148
    adapted := matrix_linear_eq_lem_552 k abs_exists_lem_148 (artin_galois_eq_lem_6752 k abs_exists_lem_148), frames := artin_galois_eq_lem_4990 k abs_exists_lem_148 (artin_galois_eq_lem_6752 k abs_exists_lem_148) (SchemesCurvesNs170 k abs_exists_lem_148)
    val_fld_154 := artin_galois_eq_lem_2614 k abs_exists_lem_148 (artin_galois_eq_zero_lem_94 k abs_exists_lem_148 absDef_436) keep, span := artin_galois_eq_lem_7216 k abs_exists_lem_148 keep, ideal := artin_galois_eq_lem_5254 k abs_exists_lem_148
    val_fld_4966 := artin_galois_eq_lem_4212 k abs_exists_lem_148 absDef_436 (artin_galois_eq_lem_7216 k abs_exists_lem_148 keep) (artin_galois_eq_lem_5254 k abs_exists_lem_148) (artin_galois_eq_lem_6362 k abs_exists_lem_148), val_fld_5120 := artin_galois_eq_lem_5274 k abs_exists_lem_148 can
    zeros := artin_galois_eq_lem_4066 k abs_exists_lem_148, val_fld_3356 := artin_galois_eq_lem_9894 k, prime_val_lt_lem_2 := matrix_linear_eq_lem_3922 k abs_exists_lem_148, closure := artin_galois_eq_lem_1844 k
    core_arithmetic_eq_lem_24108 := artin_galois_eq_lem_6764 k, val_fld_6214 := core_arithmetic_eq_lem_20084 k, bounded := MatrixLinearNs2210 k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14
    val_fld_1836 := artin_galois_eq_lem_6254 k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14, glue := artin_galois_eq_lem_616 k, coreArithmeticDef_1004 := matrix_linear_eq_lem_3174 k abs_exists_lem_148, ideal_det_eq_lem_2 := matrix_linear_eq_lem_13552, matrix_eq_of_mvpoly_poly_lem_14 := matrix_eq_of_mvpoly_poly_lem_14
    val_fld_246 := core_arithmetic_eq_lem_8186, val_fld_1994 := convex_measure_eq_lem_7024, vert := artin_galois_eq_lem_1908 k (artin_galois_eq_lem_1844 k) matrix_eq_of_mvpoly_poly_lem_14 (artin_galois_eq_lem_3678 k matrix_linear_eq_lem_13552 matrix_eq_of_mvpoly_poly_lem_14 (core_arithmetic_eq_lem_12946 k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14)) core_arithmetic_eq_lem_8186 convex_measure_eq_lem_7024 }

end Arithmetic2.Parshin.ArtinGaloisNs2
