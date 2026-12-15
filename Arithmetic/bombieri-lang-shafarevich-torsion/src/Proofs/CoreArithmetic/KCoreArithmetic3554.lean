import Proofs.CoreArithmetic.KDetEq366
import Proofs.CoreArithmetic.KMul
import Proofs.MatrixLinear.MatrixLinearNs2454DetLeMatrix
import Proofs.MatrixLinear.KMatrixLinearExists
import Proofs.ArtinGalois.KArtinGaloisNs2140
import Proofs.MatrixLinear.PolynomialRingsNs120Proj
import Proofs.MatrixLinear.KSumMem1478
import Proofs.CoreArithmetic.KSumMem1478
import Proofs.CoreArithmetic.KCoreArithmeticEqPart6
import Proofs.PolynomialRings.PolynomialRingsNs16AbsEq14
import Proofs.PolynomialRings.KMvpolyPolySupp
import Proofs.MatrixLinear.KMatrixLogSupp
import Proofs.ArtinGalois.KDetEqMatrix
import Proofs.MatrixLinear.KDetCardMem
import Proofs.PolynomialRings.KMatrixLinear900
import Proofs.PolynomialRings.KExt
import Proofs.CoreArithmetic.KCoreArithmeticEqPart8
import Proofs.MatrixLinear.KLinearRecurrenceEq
import Proofs.PolynomialRings.KMatrixLinearExists
import Proofs.ArtinGalois.KArtinGaloisEqPart2
import Proofs.ArtinGalois.KMatrixLinearEq
import Proofs.CoreArithmetic.KConvexMeasureEnds
import Proofs.ArtinGalois.KAbelianHeights2
import Proofs.PolynomialRings.KPolynomialRingsEqPart3
import Proofs.MatrixLinear.KConvexMeasureMem
import Proofs.MatrixLinear.KMatrixLinearEqPart2
import Proofs.ArtinGalois.KArtinGaloisNs1584
import Proofs.CoreArithmetic.KSchemesCurvesNs806
import Proofs.ArtinGalois.KArtinGaloisEq
import Proofs.CoreArithmetic.KCoreArithmeticEqPart5
import Proofs.ArtinGalois.KArtinGalois1672
import Proofs.PolynomialRings.PolynomialRingsNs684PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs570CoreArithmetic2
import Proofs.ArtinGalois.KSumLe616
import Proofs.PolynomialRings.KIdealPrimeEq
import Proofs.ArtinGalois.PolynomialRingsNs1746SumExists8
import Proofs.CoreArithmetic.KPolynomialRingsEqPart2
import Proofs.PolynomialRings.KArtinGaloisExists
import Proofs.ArtinGalois.KMono
import Proofs.CoreArithmetic.KCoreArithmeticEqPart4
import Proofs.ArtinGalois.KIff
import Proofs.ArtinGalois.KPolynomialRingsEq
import Proofs.CoreArithmetic.BCoreArithmetic2436
import Proofs.CoreArithmetic.TopCoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs558Exists48
import Proofs.CoreArithmetic.CoreArithmeticNs2694MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2900MatrixLinearMvpoly

open UniformBounds.Top

namespace ProjectiveVarieties.K

theorem core_arithmetic_prop_lem_3554 : CoreArithmeticStruct396 where
  loc := det_eq_lem_366
  val_fld_6200 := det_eq_lem_8
  val_fld_4634 := matrix_linear_eq_lem_10560
  val_fld_3432 := matrix_linear_exists_lem_180
  extend := ArtinGaloisNs2140
  card_exists_lem_20 := matrix_linear_eq_lem_14018
  matrixDef_882 := sum_eq_lem_2340
  det_sum_exists_of_matrix_lem := core_arithmetic_eq_lem_24822
  val_fld_4986 := core_arithmetic_eq_lem_21644
  val_fld_1454 := mvpoly_poly_supp_eq_lem_14
  invariant := polynomial_rings_eq_lem_5090
  val_fld_60 := matrix_linear_eq_lem_9754
  tensor := ConvexMeasureNs410
  split := SchemesCurvesNs842

theorem core_arithmetic_prop_lem_192 : CoreArithmeticStruct436 where
  fields := polynomial_rings_eq_lem_4428
  abelianHeightsDef_314 := polynomial_rings_eq_lem_4532
  atlas := core_arithmetic_eq_lem_22418
  val_fld_3196 := ConvexMeasureNs1792
  val_fld_3568 := polynomial_rings_eq_lem_7454
  germ := artin_galois_eq_lem_1334
  matrix_linear_eq_lem_10358 := matrix_linear_eq_lem_3636
  positive := ConvexMeasureEndsNs
  val_fld_5306 := artin_galois_eq_lem_4150
  IsAbsExistsPred204 := polynomial_rings_eq_lem_6744
  val_fld_5310 := matrix_linear_eq_lem_7172
  count := matrix_linear_eq_lem_6952
  constants := ArtinGaloisNs1584
  restrict := SchemesCurvesNs806
  val_fld_398 := artin_galois_eq_lem_8192
  val_fld_4260 := core_arithmetic_eq_lem_8400
  val_fld_3256 := artin_galois_eq_lem_1652
  polynomial_rings_eq_lem_2196 := polynomial_rings_eq_lem_6852
  diagonal := matrix_linear_eq_lem_6240
  contra := artin_galois_eq_lem_2442
  core_arithmetic_eq_lem_7042 := polynomial_rings_prop_lem_116
  val_fld_5362 := artin_galois_iff_lem_706
  combinatorics_graph_eq_lem_2160 := polynomial_rings_eq_lem_6348
  mvpolyPolyMvpolyDef_102 := polynomial_rings_eq_lem_4074
  val_fld_2316 := artin_galois_eq_lem_6964
  toFrame := core_arithmetic_eq_lem_18540

theorem core_arithmetic_eq_lem_2878 : CoreArithmeticStruct478 :=
  have o := B.core_arithmetic_eq_lem_4522
  ⟨core_arithmetic_eq_lem_1326 core_arithmetic_prop_lem_3554, o.val_fld_4424, o.schemes_curves_eq_lem_248, o.val_fld_6454, o.val_fld_2244, SmoothHypersurfaces.core_arithmetic_prop_lem_2436.val_fld_1766 (SmoothHypersurfaces.core_arithmetic_prop_lem_2436.desc o.val_fld_4424), o.matrix_linear_mem_of_val_lem, o.val_fld_3980, o.val_fld_6650, o.artin_galois_prop_lem_1672, o.rings, o.val_fld_5226,
    B.artin_galois_eq_lem_8248 SmoothHypersurfaces.core_arithmetic_eq_lem_19960.val_fld_3556 o.val_fld_4424, core_arithmetic_eq_lem_806, core_arithmetic_eq_lem_12776, core_arithmetic_eq_lem_3032, core_arithmetic_eq_lem_6032, core_arithmetic_eq_lem_16258, core_arithmetic_eq_lem_5950, core_arithmetic_eq_lem_456, core_arithmetic_eq_lem_4902, core_arithmetic_eq_lem_25228, core_arithmetic_eq_lem_1170, core_arithmetic_eq_lem_2280, core_arithmetic_eq_lem_11890, core_arithmetic_eq_lem_7414, core_arithmetic_eq_lem_23116, core_arithmetic_eq_lem_18750,
    ArtinGaloisNs928.PolynomialRingsNs558.val_exists_lem_48 (ArtinGaloisNs928.MatrixLinearNs2900.matrix_linear_eq_lem_3268 core_arithmetic_eq_lem_806 core_arithmetic_eq_lem_3032 core_arithmetic_eq_lem_12776 core_arithmetic_eq_lem_6032) core_arithmetic_eq_lem_23116 core_arithmetic_eq_lem_7414 ArtinGaloisNs928.CoreArithmeticNs2694.matrix_linear_exists_lem_198⟩

theorem core_arithmetic_eq_lem_172 : ValAbsStruct4 := (matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_2878 core_arithmetic_prop_lem_192).2

theorem core_arithmetic_eq_lem_12298 : D.CoreArithmeticStruct100 :=
  have o := B.core_arithmetic_eq_lem_4522
  have b := B.core_arithmetic_prop_lem_2436
  have convexMeasureDef_662 := b.val_fld_4734 o
  ⟨o, b.val_fld_6150 o, b.val_fld_3558 o, convexMeasureDef_662, b.val_fld_1260 o, b.val_fld_4018 o convexMeasureDef_662 (b.val_fld_6184 o convexMeasureDef_662 (b.val_fld_1260 o)), b.ideal_det_eq_lem_2 o,
    b.val_fld_30 o, b.val_fld_1512 o⟩

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CoreArithmeticNs2538

theorem core_arithmetic_eq_lem_7042 : AbsStruct40 := K.artin_galois_eq_lem_444 K.core_arithmetic_eq_lem_2878 (K.matrix_linear_prop_lem_2180 K.core_arithmetic_eq_lem_2878 K.core_arithmetic_prop_lem_192).1

theorem ArtinGaloisStruct12 : Base := K.polynomial_rings_eq_lem_1302 K.core_arithmetic_eq_lem_12298 B.core_arithmetic_eq_lem_936 K.core_arithmetic_eq_lem_172

end ProjectiveVarieties.CoreArithmeticNs2538
