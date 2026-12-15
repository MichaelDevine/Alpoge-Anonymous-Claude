import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticNs16
import Proofs.CoreArithmetic.CoreArithmeticNs3090SchemesCurvesNs36
import Proofs.CoreArithmetic.CoreArithmeticNs432SchemesCurvesNs36
import Proofs.CoreArithmetic.CoreArithmeticNs1846SchemesCurvesNs36
import Proofs.PolynomialRings.MatrixLinearNs812MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs860PolynomialRingsExists
import Proofs.PolynomialRings.PolynomialRingsNs860ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs860SumExistsLin
import Proofs.MatrixLinear.MatrixLinearNs1470CombinatoricsGraphNs1064
import Proofs.MatrixLinear.MatrixLinearNs2894MatrixLinearLt
import Proofs.MatrixLinear.MatrixLinearNs2296Cone2

set_option autoImplicit false
namespace OptimalSubvarieties.MatrixLinearNs1428
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
theorem core_arithmetic_eq_lem_4374 (r : ConvexMeasureNs1754) (e : Ext) : IsZmodEqPred ∧ IsComplexAnalyticExistsPred46 ∧ IsPolynomialRingsEqPred1350 :=
  have val_fld_3392 : DiffOnDiffAnalyticStruct := r.val_fld_3392
  have val_fld_1514 : MvpolyPolyIdealStruct112 := r.val_fld_1514
  have val_fld_5182 : IsZmodEqPred := r.val_fld_5182 e.val_fld_5744 e.val_fld_1560
  have val_fld_526 : AnalyticConvexAbsStruct := r.val_fld_526
  have val_fld_5000 : IsDerivInjExistsPred8 := r.val_fld_5000 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_3830 e.val_fld_5778 e.val_fld_5832 e.val_fld_4704 val_fld_526 val_fld_1514 val_fld_5182
  have val_fld_1490 : IsPolyDiffExistsPred := r.val_fld_1490
  have val_fld_2556 : IsMvpolyPolyAnalyticExistsPred6 := r.val_fld_2556 e.val_fld_5778 e.val_fld_3024
  have val_fld_242 : MvpolyPolyAnalyticStruct4 := r.val_fld_242 e.val_fld_6304
  have val_fld_3696 : IsMvpolyPolyMemPred2 := r.val_fld_3696 e.val_fld_5778 e.val_fld_6304 val_fld_2556 val_fld_242
  have val_fld_5200 : IsAnalyticDerivInjMemPred := r.val_fld_5200 e.val_fld_1898 e.val_fld_5486 e.val_fld_6320 e.val_fld_5094 e.val_fld_1424 e.val_fld_2760 e.val_fld_6084 val_fld_1490 val_fld_3696
  have val_fld_4080 : IsAnalyticAbsExistsPred4 := r.val_fld_4080
  have val_fld_5014 : IsDerivInjExistsPred6 := r.val_fld_5014 e.val_fld_1272 e.val_fld_6320 e.val_fld_2760
  have val_fld_6392 : IsDiffOnDiffMatrixLePred := abs_eq_zero_lem_254 e.val_fld_5832 e.val_fld_4070 val_fld_3392 val_fld_1514 val_fld_5182 val_fld_5000 val_fld_5200 val_fld_4080 val_fld_5014
  have val_fld_3468 : IsComplexAnalyticMemPred4 := r.val_fld_3468 e.val_fld_4958 e.polynomial_rings_le_lem_644
  have val_fld_3270 : IsMvpolyPolyAnalyticEventuallyPred := r.val_fld_3270 e.val_fld_5744 e.val_fld_5548 e.val_fld_5166 val_fld_3468
  have val_fld_384 : IsNormExistsPred36 := r.val_fld_384 e.val_fld_4382 e.hJ2 e.val_fld_5778
  have val_fld_1672 : IsAnalyticNormAbsExistsPred2 := r.val_fld_1672 e.hJ1 e.hJ2 e.val_fld_5744 e.val_fld_1542
  have val_fld_2634 : IsDiscrFinrankLogExistsPred22 := r.val_fld_2634 e.val_fld_1226 val_fld_1672
  have val_fld_136 : IsDerivInjAbsExistsPred := r.val_fld_136 e.val_fld_1560 val_fld_526 val_fld_5182 val_fld_384 val_fld_2634 val_fld_5200
  have val_fld_5040 : IsDetExistsPred4 := r.val_fld_5040 e.val_fld_3134 e.val_fld_2852 e.val_fld_170 e.val_fld_4216
  have val_fld_3796 : IsDetExistsPred28 := r.val_fld_3796 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 e.val_fld_6440 e.val_fld_1560 e.val_fld_5832 val_fld_5182 val_fld_5040
  have h_step_hyp_6830 : IsDetDerivInjExistsPred := complex_analytic_eq_lem_186 e.val_fld_5778 e.val_fld_6440 e.val_fld_4070
  have val_fld_6186 : IsAnalyticAbsExistsPred6 := r.val_fld_6186 e.val_fld_4070 val_fld_4080
  have h_eq_hyp_6726 : IsComplexAnalyticExistsPred46 := complex_analytic_eq_lem_362 e.val_fld_284 e.val_fld_1560 e.val_fld_5832 e.val_fld_196 val_fld_5182 val_fld_5000 val_fld_136 val_fld_5040 val_fld_3796 h_step_hyp_6830 val_fld_6186 val_fld_5014
  have val_fld_1018 : IsMvpolyPolyEqPred36 := r.val_fld_1018
  have val_fld_5230 : ArtinGaloisNs3144 := r.val_fld_5230 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672
  have hHT : ComplexAnalyticNs108 := r.hHT e.val_fld_5744
  have val_fld_5736 : IsMvpolyPolySubmoduleMemPred := r.val_fld_5736 val_fld_5230 hHT e.val_fld_1100
  have val_fld_6212 : IsSubmoduleIffPred6 := r.val_fld_6212 e.val_fld_318 val_fld_5230 hHT e.val_fld_2034 val_fld_5736
  have val_fld_5850 : IsMvpolyPolyMemPred12 := r.val_fld_5850 e.hJ1 e.val_fld_5744 e.val_fld_3732 e.val_fld_2980 e.val_fld_2940
  have val_fld_5946 : IsComplexAnalyticLePred8 := r.val_fld_5946
  have val_fld_558 : IsMvpolyPolyExistsPred188 := r.val_fld_558 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 val_fld_1672 val_fld_3468 val_fld_5946
  have val_fld_976 : IsPolynomialRingsEqPred18 := r.val_fld_976 val_fld_5230 hHT
  have val_fld_5042 : IsMvpolyPolyDerivEventuallyPred2 := r.val_fld_5042 e.val_fld_5548
  have val_fld_6544 : CoreArithmeticNs3092 := r.val_fld_6544 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_5744 e.val_fld_750 e.val_fld_1100 val_fld_5042
  have val_fld_4998 : IsMvpolyPolyEqPred84 := r.val_fld_4998 hHT val_fld_976 val_fld_6544
  have val_fld_3994 : SubmoduleMatrixStruct := r.val_fld_3994
  have val_fld_3286 : IsSubmoduleExistsPred42 := r.val_fld_3286
  have val_fld_1866 : IsMatrixLinearExistsPred242 := r.val_fld_1866 e.hJ1 val_fld_1672
  have val_fld_250 : IsMvpolyPolyEventuallyPred14 := r.val_fld_250 e.val_fld_6038 e.val_fld_5548 e.hK2 val_fld_2556
  have val_fld_1256 : PolynomialRingsNs1400 := r.val_fld_1256 e.val_fld_4958
  have val_fld_344 : IsMatrixLinearExistsPred408 := r.val_fld_344 val_fld_5230 hHT val_fld_6544
  have val_fld_4974 : IsMatrixLinearExistsPred496 := r.val_fld_4974 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672 val_fld_250 val_fld_1256 val_fld_5042 val_fld_344
  have val_fld_5022 : TorsionPoints := r.val_fld_5022
  have hD0 : CoreArithmeticNs646 := r.hD0 val_fld_5022 val_fld_4998 val_fld_3286 val_fld_1866 val_fld_4974
  have val_fld_1042 : IsSubmoduleAbsExistsPred48 := r.val_fld_1042 val_fld_5042 val_fld_6212
  have val_fld_3716 : CoreArithmeticNs1616 := r.val_fld_3716 val_fld_4998 val_fld_3994 val_fld_3286 val_fld_1866 val_fld_4974 hD0 val_fld_1042
  have val_fld_2698 : IsDiffOnDiffAbsExistsPred2 := r.val_fld_2698 e.val_fld_1542
  have val_fld_456 : IsMatrixLinearExistsPred298 := r.val_fld_456 e.hJ1 val_fld_6212 val_fld_344
  have val_fld_5446 : IsDiffOnDiffEqPred4 := r.val_fld_5446 e.val_fld_4958 e.hJ1 e.val_fld_5744 val_fld_1672 val_fld_250 val_fld_2698 val_fld_5042 val_fld_6212 val_fld_456
  have val_fld_2744 : CoreArithmeticNs3740 := r.val_fld_2744 val_fld_4998 val_fld_6212 val_fld_3994 val_fld_1866 val_fld_5446
  have val_fld_2008 : IsSubmoduleSumMemPred := r.val_fld_2008 val_fld_5022
  have val_fld_5514 : IsArtinGaloisExistsPred578 := r.val_fld_5514 val_fld_5022 val_fld_2008
  have val_fld_844 : IsSubmoduleAbsProdEventuallyPred := r.val_fld_844 e.val_fld_388 e.val_fld_346 val_fld_5022 val_fld_5514
  have h_step_hyp_28030 : IsMvpolyPolyExistsPred42 := matrix_linear_eq_lem_4658 e.hL2 e.val_fld_5648 e.val_fld_388 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_1450 e.val_fld_4914 e.val_fld_5778 e.val_fld_5798 e.val_fld_2940 val_fld_6212 val_fld_5850 val_fld_558 val_fld_3716 val_fld_2744 val_fld_844
  have val_fld_1964 : ArtinGaloisStruct484 := r.val_fld_1964 e.hL2 e.val_fld_5750 e.val_fld_5648 e.val_fld_14 e.val_fld_346 e.val_fld_1226
  have val_fld_5702 : IsMvpolyPolyExistsPred184 := r.val_fld_5702 e.val_fld_4958 e.val_fld_4070 e.val_fld_5548 val_fld_3696
  have val_fld_1406 : IsComplexAnalyticNeZeroPred := r.val_fld_1406 e.val_fld_4420 e.val_fld_2330 e.val_fld_346
  have val_fld_2484 : IsSubmoduleEventuallyPred2 := r.val_fld_2484 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_388
  have val_fld_2486 : IsMvpolyPolyExistsPred266 := r.val_fld_2486 e.val_fld_5668 e.val_fld_2330
  have val_fld_4666 : IsComplexAnalyticExistsPred2 := r.val_fld_4666 e.val_fld_4420 e.val_fld_2330
  have val_fld_2722 : IsSubmoduleMemPred16 := r.val_fld_2722 e.val_fld_388 e.val_fld_5166 e.val_fld_4914 val_fld_2486 val_fld_4666
  have val_fld_2064 : IsMatrixLinearEqPred862 := r.val_fld_2064 e.val_fld_388 e.val_fld_346 e.val_fld_5166 e.val_fld_1450 val_fld_2722
  have h_step_hyp_62550 : IsPolynomialRingsEqPred1350 := matrix_linear_eq_lem_714 e.val_fld_4958 e.val_fld_5094 e.val_fld_1708 e.val_fld_2436 e.val_fld_2610 val_fld_1018 val_fld_1490 h_step_hyp_28030 val_fld_1964 val_fld_5702 val_fld_1406 val_fld_2484 val_fld_2064
  ⟨val_fld_5182, h_eq_hyp_6726, h_step_hyp_62550⟩
end OptimalSubvarieties.MatrixLinearNs1428
namespace MixedShimura.CoreArithmeticNs2352
open PureShimura
theorem linear_recurrence_eq_zero_of_submodule_matrix_lem_2 : OptimalSubvarieties.MatrixLinearNs1428.IsZmodEqPred ∧ OptimalSubvarieties.MatrixLinearNs1428.IsComplexAnalyticExistsPred46 ∧ OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350 := OptimalSubvarieties.MatrixLinearNs1428.core_arithmetic_eq_lem_4374 (CoreArithmeticNs1846.core_arithmetic_eq_lem_9782 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_8738 ⟨⟩)
theorem matrix_linear_nonempty_lem_12 : MatrixLinearNs642.IsPolynomialRingsExistsPred100 := MatrixLinearNs642.MatrixLinearNs2894.artin_galois_iff_lem_332 (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22408 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_21636 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_7694 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_664 ⟨⟩)
theorem combinatorics_graph_eq_lem_462 : MatrixLinearNs642.IsMatrixLinearExistsPred158 := MatrixLinearNs642.MatrixLinearNs2296.combinatorics_graph_eq_lem_462 (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22408 ⟨⟩)
theorem abs_prod_exists_lem_2 : MatrixLinearNs806.IsMatrixLinearExistsPred538 := MatrixLinearNs806.MatrixLinearNs812.abs_prod_exists_lem_2 (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22408 ⟨⟩) matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462
theorem matrix_linear_eq_lem_1756 : MatrixLinearNs806.IsMatrixLinearExistsPred252 := MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_1756 (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_3062 ⟨⟩)
theorem artin_galois_eq_lem_6502 : MatrixLinearNs806.IsPolynomialRingsExistsPred170 := MatrixLinearNs806.MatrixLinearNs812.artin_galois_eq_lem_6502
  (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_3062 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_19012 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_12162 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_13928 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩)
theorem matrix_linear_eq_lem_2540 : MatrixLinearNs806.IsMatrixExistsPred190 := MatrixLinearNs806.MatrixLinearNs812.polynomial_rings_prop_lem_1110
  (CoreArithmeticNs1846.core_arithmetic_eq_lem_5212 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_6464 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_12026 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_17346 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22502 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_19012 ⟨⟩)
  (CoreArithmeticNs1846.core_arithmetic_eq_lem_13928 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_4004 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_16212 ⟨⟩) (MatrixLinearNs642.MatrixLinearNs1470.matrixLinearDef_1116 matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462) (CoreArithmeticNs432.core_arithmetic_eq_lem_22304 ⟨⟩)
  (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩)
theorem mvpolyPolySumDef_2 : MatrixLinearNs806.IsProdExistsPred6 := MatrixLinearNs806.PolynomialRingsNs860.mvpolyPolySumDef_2 (CoreArithmeticNs432.core_arithmetic_eq_lem_25046 ⟨⟩)
theorem IsMvpolyPolyLtPred : MatrixLinearNs806.ArtinGaloisStruct120 := MatrixLinearNs806.PolynomialRingsNs860.IsMvpolyPolyLtPred
  (CoreArithmeticNs432.core_arithmetic_eq_lem_20280 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_7672 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4958 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4008 ⟨⟩)
  (CoreArithmeticNs432.core_arithmetic_eq_lem_5786 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_22304 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_2328 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_12524 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_16022 ⟨⟩)
  (CoreArithmeticNs432.core_arithmetic_eq_lem_21466 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_10198 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24486 ⟨⟩)
theorem mvpolyPolyIdealDef_138 : MatrixLinearNs806.MatrixLinearNs1270 := MatrixLinearNs806.PolynomialRingsNs860.mvpolyPolyIdealDef_138
  (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_2904 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_5186 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_25046 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4342 ⟨⟩)
  (CoreArithmeticNs432.core_arithmetic_eq_lem_23730 ⟨⟩) IsMvpolyPolyLtPred mvpolyPolySumDef_2 matrix_linear_eq_lem_2540
theorem core_arithmetic_eq_lem_2542 : OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred20 := CoreArithmeticNs1846.core_arithmetic_eq_lem_21738 ⟨⟩
section
open PureShimura.Z
theorem complex_analytic_prop_of_mvpoly_poly_lem_14 : Z.IsComplexAnalyticEventuallyPred10 := PolynomialRingsNs856.artin_galois_eq_lem_1598 (CoreArithmeticNs432.core_arithmetic_eq_lem_4450 ⟨⟩) OptimalSubvarieties.MatrixLinearNs1842.K.abelian_heights_eq_lem_2546 (CoreArithmeticNs432.core_arithmetic_eq_lem_22150 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_18154 ⟨⟩) A.coeffSumDef_2 A.complex_analytic_eq_lem_852 A.core_arithmetic_eq_lem_21776 A.artin_galois_exists_lem_598
theorem galois_mem_lem_4 : Z.CoreArithmeticNs4000 := ConvexMeasureSitesNs.galois_mem_lem_4 (CoreArithmeticNs432.core_arithmetic_eq_lem_13584 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_1074 ⟨⟩)
theorem core_arithmetic_eq_of_matrix_lem_476 : Z.CoreArithmeticNs2850 := ConvexMeasureSitesNs.core_arithmetic_eq_of_matrix_lem_476 (CoreArithmeticNs432.core_arithmetic_eq_lem_7528 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21152 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4154 ⟨⟩) A.matrix_linear_eq_lem_6230 galois_mem_lem_4
theorem deriv_eq_of_has_deriv_lem : Z.IsPrimeValLtPred := ConvexMeasureSitesNs.deriv_eq_of_has_deriv_lem (CoreArithmeticNs432.core_arithmetic_eq_lem_7528 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21152 ⟨⟩) A.den A.euclid_norm_eq_lem_8
theorem sum_eq_lem_52 : Z.IsNormExistsPred52 :=
  have cn := CoreArithmeticNs432.core_arithmetic_eq_lem_7528 ⟨⟩
  have matrix_linear_le_lem_368 := CoreArithmeticNs432.core_arithmetic_eq_lem_21152 ⟨⟩
  have coreArithmeticDef_1672 := CoreArithmeticNs432.core_arithmetic_eq_lem_21964 ⟨⟩
  have finrankDef_12 := CoreArithmeticNs432.core_arithmetic_eq_lem_15506 ⟨⟩
  CoreArithmeticNs226.polynomial_rings_eq_lem_4752 PolynomialRingsNs1498.mvpoly_poly_coeff_eq_zero_lem_24 PolynomialRingsNs1498.matrix_linear_eq_lem_9372 A.coeffSumDef_2 matrix_linear_le_lem_368 finrankDef_12 cn (CoreArithmeticNs432.core_arithmetic_eq_lem_16498 ⟨⟩) L.card_abs_eq_lem_4 (CoreArithmeticNs432.core_arithmetic_eq_lem_5544 ⟨⟩) (PolynomialRingsNs1000.sumDef_10 cn matrix_linear_le_lem_368) PolynomialRingsNs1000.matrix_det_eq_lem_218
    (PolynomialRingsNs1498.ArtinGaloisStruct2 cn PolynomialRingsNs1000.mid PolynomialRingsNs1000.matrix_det_eq_lem_218) (CoreArithmeticNs3500.polynomial_rings_eq_lem_184 (CoreArithmeticNs186.core_arithmetic_eq_lem_7348 cn matrix_linear_le_lem_368 coreArithmeticDef_1672) cn) (PolynomialRingsNs1498.idealSubmoduleDef (CoreArithmeticNs186.matrix_linear_eq_of_finrank_lem cn matrix_linear_le_lem_368 coreArithmeticDef_1672 (CoreArithmeticNs432.core_arithmetic_eq_lem_8624 ⟨⟩))
      (CoreArithmeticNs3500.combinatorics_graph_eq_lem_1058 (CoreArithmeticNs186.low cn matrix_linear_le_lem_368 coreArithmeticDef_1672) (CoreArithmeticNs186.core_arithmetic_eq_lem_7348 cn matrix_linear_le_lem_368 coreArithmeticDef_1672) PolynomialRingsNs1000.matrix_det_eq_lem_218 (CoreArithmeticNs432.core_arithmetic_eq_lem_16704 ⟨⟩) finrankDef_12 cn)) (ConvexMeasureSitesNs.artin_galois_eq_lem_6632 finrankDef_12 (CoreArithmeticNs432.core_arithmetic_eq_lem_9724 ⟨⟩))
    (ComplexAnalyticNs86.complex_analytic_eq_lem_536 (CoreArithmeticNs432.core_arithmetic_eq_lem_17930 ⟨⟩) L.core_arithmetic_eq_lem_4782 L.core_arithmetic_mem_lem_478 (CoreArithmeticNs432.core_arithmetic_eq_lem_336 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_11246 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_10416 ⟨⟩)) ConvexMeasureSitesNs.core_arithmetic_eq_lem_18454 core_arithmetic_eq_of_matrix_lem_476
end
theorem artinGaloisDef_132 (S : WittSubspaceNs1120) (e : IsPolynomialRingsEqPred S) : IsArtinGaloisEqPred1432 S := CoreArithmeticNs432.core_arithmetic_eq_lem_22618 ⟨⟩ S e (CoreArithmeticNs432.core_arithmetic_eq_lem_6044 ⟨⟩ S e) (CoreArithmeticNs432.core_arithmetic_eq_lem_8504 ⟨⟩ S)
theorem matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20 := CoreArithmeticNs432.core_arithmetic_eq_lem_24598 ⟨⟩
theorem core_arithmetic_eq_lem_4800 : OptimalSubvarieties.MatrixLinearNs1842.IsValNormNeZeroPred := CoreArithmeticNs1846.core_arithmetic_eq_lem_22958 ⟨⟩
theorem artinGaloisDef_14 : MatrixLinearNs2372.MvpolyPolyIdealStruct116 := CoreArithmeticNs432.core_arithmetic_eq_lem_20280 ⟨⟩
theorem matrix_linear_le_lem_378 (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) : H.IsPolynomialRingsLtPred34 (S.C D) := CoreArithmeticNs432.core_arithmetic_eq_lem_8664 ⟨⟩ (CoreArithmeticNs432.core_arithmetic_eq_lem_4008 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_3780 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24894 ⟨⟩) S D
end MixedShimura.CoreArithmeticNs2352
namespace MixedShimura
open CoreArithmeticNs2352
theorem core_arithmetic_eq_lem_3384 : CoreArithmeticStruct268 := ⟨
  (CoreArithmeticNs1846.core_arithmetic_eq_lem_5050 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_7944 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_9982 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_12406 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_23222 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_15054 ⟨⟩),
  linear_recurrence_eq_zero_of_submodule_matrix_lem_2.1, (CoreArithmeticNs1846.core_arithmetic_eq_lem_15580 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_22150 ⟨⟩)⟩
theorem core_arithmetic_eq_lem_4802 : CoreArithmeticStruct38 := ⟨
  (CoreArithmeticNs432.core_arithmetic_eq_lem_7672 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_4958 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_4008 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_5786 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_24172 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_21624 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_23114 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_5670 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_15866 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_4060 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_4384 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_8142 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_16222 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_20756 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_1330 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_21466 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_19462 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_19596 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_21966 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_8152 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_20232 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_11378 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_8756 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_20030 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_7528 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_24142 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_21152 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_15506 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_6026 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_16704 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_15864 ⟨⟩), (CoreArithmeticNs3090.core_arithmetic_eq_lem_4116 ⟨⟩), (CoreArithmeticNs3090.core_arithmetic_eq_lem_8298 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_11246 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_22304 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_2328 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_12524 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_16022 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_2904 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_24486 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_11280 ⟨⟩)⟩
theorem core_arithmetic_eq_lem_14936 : CoreArithmeticStruct132 := ⟨
  (CoreArithmeticNs432.core_arithmetic_eq_lem_5186 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_25046 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_18172 ⟨⟩), abs_prod_exists_lem_2, matrix_linear_eq_lem_1756, artin_galois_eq_lem_6502, matrix_linear_eq_lem_2540, mvpolyPolySumDef_2, IsMvpolyPolyLtPred, mvpolyPolyIdealDef_138,
  (CoreArithmeticNs432.core_arithmetic_eq_lem_1074 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_7258 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_14244 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_12626 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_20904 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_5978 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_19648 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_2696 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_24048 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_11190 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_23730 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_16478 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_18052 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_3780 ⟨⟩),
  (CoreArithmeticNs432.core_arithmetic_eq_lem_13906 ⟨⟩)⟩
theorem o : CoreArithmeticNs16 := ⟨
  (CoreArithmeticNs432.core_arithmetic_eq_lem_20206 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_23880 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_6194 ⟨⟩), (CoreArithmeticNs432.core_arithmetic_eq_lem_25344 ⟨⟩), linear_recurrence_eq_zero_of_submodule_matrix_lem_2.2.1, linear_recurrence_eq_zero_of_submodule_matrix_lem_2.2.2,
  (CoreArithmeticNs3090.core_arithmetic_eq_lem_7324 ⟨⟩), (CoreArithmeticNs1846.core_arithmetic_eq_lem_680 ⟨⟩), core_arithmetic_eq_lem_2542, core_arithmetic_eq_lem_4800, complex_analytic_prop_of_mvpoly_poly_lem_14, sum_eq_lem_52, core_arithmetic_eq_of_matrix_lem_476, galois_mem_lem_4, deriv_eq_of_has_deriv_lem, PureShimura.Z.A.matrix_linear_eq_lem_918,
  (CoreArithmeticNs432.core_arithmetic_eq_lem_20764 ⟨⟩), artinGaloisDef_132, matrix_linear_iff_of_submodule_lem_24, matrix_linear_le_lem_378, artinGaloisDef_14⟩
end MixedShimura
