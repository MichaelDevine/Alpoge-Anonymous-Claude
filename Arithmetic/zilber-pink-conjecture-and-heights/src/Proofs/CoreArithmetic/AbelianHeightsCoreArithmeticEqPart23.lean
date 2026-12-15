module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart13
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart47
public import Proofs.PolynomialRings.AbelianHeightsSubalgebraPolynomialRingsEq
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphExists
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearMem
public import Proofs.ConvexMeasure.AbelianHeightsMatrixEq856
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart7
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart20
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart2
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearMemPart2
public import Proofs.MatrixLinear.AbelianHeightsIdealSumProd
public import Proofs.CoreArithmetic.AbelianHeightsDegLtNat
public import Proofs.CombinatoricsGraph.AbelianHeightsTorusFourierEq
public import Proofs.MatrixLinear.AbelianHeightsMatrix198
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEventually
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEventuallyPart2
public import Proofs.CoreArithmetic.AbelianHeightsAbsEq638
public import Proofs.ConvexMeasure.AbelianHeightsMatrixMatrix272
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart5
public import Proofs.WittSubspace.AbelianHeightsWeightedHomogMvpoly
public import Proofs.CombinatoricsGraph.AbelianHeightsSum576
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyTendsto
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrixPart3
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolySupp
public import Proofs.CombinatoricsGraph.AbelianHeightsCardNormLe
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEventuallyPart3
public import Proofs.WittSubspace.AbelianHeightsSumEq1236
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart16
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolySuppPart2
public import Proofs.PolynomialRings.AbelianHeightsDetNeZero
public import Proofs.PolynomialRings.AbelianHeightsMatrixEq1462
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearNe
public import Proofs.TensorLiouville.AbelianHeightsTensorLiouvilleMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixEq2674Part2
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyWeighted
public import Proofs.CoreArithmetic.AbelianHeightsArtinGalois60
public import Proofs.MatrixLinear.AbelianHeightsMatrixAbsSubset
public import Proofs.MatrixLinear.AbelianHeightsDetNeZeroPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart9
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart49
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart36
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart2
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart4
public import Proofs.MatrixLinear.AbelianHeightsMatrixDetNorm
public import Proofs.MatrixLinear.AbelianHeightsMatrixDetMatrixPart2
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart29
public import Proofs.PolynomialRings.AbelianHeightsContSum14
public import Proofs.MatrixLinear.AbelianHeightsSumLeMatrix
public import Proofs.TorusFourier.AbelianHeightsNormLeMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart12
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart11

@[expose] public section

namespace Arithmetic2.AbelianHeights

open MatrixLinearNs262

theorem core_arithmetic_eq_lem_3800 : IsMvpolyPolyMatrixExistsPred36 :=
  polynomial_rings_eq_lem_5536 combinatorics_graph_eq_lem_3452 core_arithmetic_eq_lem_10588

theorem core_arithmetic_eq_lem_6038 : IsMvpolyPolyMatrixExistsPred112 :=
  polynomial_rings_eq_lem_2214 core_arithmetic_eq_lem_3800

theorem core_arithmetic_eq_lem_22578 : TendstoInjStruct :=
  core_arithmetic_eq_lem_14670 core_arithmetic_eq_lem_13854
    (complex_analytic_eq_lem_624 (polynomial_rings_eq_lem_3406 nat_deg_norm_sum_le_lem))

theorem core_arithmetic_eq_lem_20022 : NormSumStruct :=
  core_arithmetic_eq_lem_2804 core_arithmetic_eq_lem_22578 core_arithmetic_eq_lem_21294

theorem core_arithmetic_eq_lem_12390 : PolyIdealCoeffStruct :=
  core_arithmetic_eq_zero_lem_434 core_arithmetic_eq_lem_22578 ideal_eq_lem_346

theorem core_arithmetic_eq_lem_17676 : IsMvpolyPolyDiffOnMemPred :=
  matrix_has_deriv_mem_lem matrix_linear_eq_lem_4806

theorem core_arithmetic_eq_lem_16178 : IsMatrixMemPred12 :=
  polynomial_rings_eq_lem_1700 core_arithmetic_eq_lem_17676

theorem core_arithmetic_eq_lem_10012 : IsContEqPred12 :=
  matrix_linear_eq_lem_5558 core_arithmetic_eq_lem_17676 core_arithmetic_eq_lem_16178
    mvpoly_poly_abs_eq_lem_36

theorem core_arithmetic_eq_lem_12922 : IsMvpolyPolyContExistsPred :=
  matrix_abs_subset_lem mvpoly_poly_abs_eq_lem_36 matrix_eq_lem_984
    matrix_linear_eq_lem_13832

theorem core_arithmetic_eq_lem_24968 : IsMatrixDetExistsPred56 :=
  matrix_linear_eq_lem_11638 convex_measure_eq_lem_3562 convex_measure_eq_lem_2078

theorem core_arithmetic_eq_lem_10676 (hA : IsMatrixDetMemPred8) : IsMatrixDetNormExistsPred6 :=
  matrix_linear_eq_lem_5670 core_arithmetic_eq_lem_24968 core_arithmetic_eq_lem_18104
    core_arithmetic_eq_lem_2312 core_arithmetic_eq_lem_22856 core_arithmetic_eq_lem_2676 hA

theorem core_arithmetic_prop_lem_2764 (hA : IsMatrixDetMemPred8) :
    IsMatrixDetExistsPred68 :=
  matrix_det_abs_exists_lem_2 core_arithmetic_eq_lem_24968 core_arithmetic_eq_lem_18104
    core_arithmetic_eq_lem_2312 core_arithmetic_eq_lem_22856 core_arithmetic_eq_lem_2676 hA

theorem core_arithmetic_eq_lem_5846 (hA : IsMatrixDetMemPred8) : IsMatrixDetNormExistsPred10 :=
  matrix_linear_eq_lem_7252 (core_arithmetic_eq_lem_10676 hA) core_arithmetic_eq_lem_17676
    core_arithmetic_eq_lem_16178 hA torus_fourier_eq_lem_50

theorem core_arithmetic_eq_lem_22924 (hA : IsMatrixDetMemPred8) : IsMatrixDetExistsPred46 :=
  matrix_linear_eq_lem_356 (core_arithmetic_prop_lem_2764 hA) core_arithmetic_eq_lem_17676
    core_arithmetic_eq_lem_16178 hA torus_fourier_eq_lem_50

theorem core_arithmetic_eq_lem_24234 : IsMvpolyPolyEqZeroPred6 :=
  witt_subspace_eq_lem_586 (matrix_linear_eq_lem_1248
    (matrix_linear_eq_lem_6444 core_arithmetic_eq_lem_24968 core_arithmetic_eq_lem_18104
      core_arithmetic_eq_lem_22856)
    core_arithmetic_eq_lem_17676 core_arithmetic_eq_lem_16178 torus_fourier_eq_lem_50)

theorem core_arithmetic_prop_lem_2994 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182) :
    IsMatrixNormExistsPred12 :=
  combinatorics_graph_eq_lem_2376 (core_arithmetic_eq_lem_5846 hA) hA hR core_arithmetic_eq_lem_3800
    core_arithmetic_eq_lem_16178

theorem core_arithmetic_prop_lem_164 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182) :
    IsMvpolyPolyWeightedHomogExistsPred26 :=
  witt_subspace_exists_lem_92 (witt_subspace_eq_lem_2556 (core_arithmetic_eq_lem_22924 hA))
    (matrix_linear_eq_lem_4308 core_arithmetic_eq_lem_10012 mvpoly_poly_abs_eq_lem_36) hA
    matrix_linear_eq_lem_3052 hR matrix_eq_lem_612 tensor_liouville_eq_lem_156
    (exp_norm_exists_lem_16 matrix_linear_eq_lem_4806 core_arithmetic_eq_lem_16178
      core_arithmetic_eq_lem_3800)

theorem core_arithmetic_prop_lem_3718 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182) :
    IsMvpolyPolyWeightedHomogExistsPred38 :=
  matrix_linear_eq_lem_12014 combinatorics_graph_eq_lem_1984 card_le_lem_64
    (core_arithmetic_prop_lem_164 hA hR)

theorem core_arithmetic_prop_lem_3878 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182) :
    IsMvpolyPolyExistsPred196 :=
  matrix_linear_eq_lem_1852 (combinatorics_graph_eq_lem_704 combinatorics_graph_eq_lem_1984
    card_le_lem_64 (witt_subspace_eq_lem_1604 (core_arithmetic_prop_lem_164 hA hR)))

theorem core_arithmetic_prop_lem_2080 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182)
    (hI : IsMvpolyPolyExistsPred244) : MatrixLinearNs262.IsMvpolyPolyCoeffExistsPred42 :=
  matrix_linear_eq_lem_4064 (core_arithmetic_prop_lem_2994 hA hR) hI core_arithmetic_eq_lem_20022
    core_arithmetic_eq_lem_24234 (matrix_linear_eq_lem_4410 combinatorics_graph_eq_lem_1984) matrix_eq_lem_984
    core_arithmetic_eq_lem_10012 mvpoly_poly_abs_eq_lem_36

theorem core_arithmetic_prop_lem_1316 (hA : IsMatrixDetMemPred8) (hR : IsMatrixExistsPred182)
    (hI : IsMvpolyPolyExistsPred244) : IsMatrixLinearExistsPred84 :=
  matrix_linear_eq_lem_13100 (core_arithmetic_prop_lem_2080 hA hR hI) core_arithmetic_eq_lem_24234
    matrix_eq_lem_984 core_arithmetic_eq_lem_10012 mvpoly_poly_abs_eq_lem_36
    core_arithmetic_eq_lem_12922

end Arithmetic2.AbelianHeights
