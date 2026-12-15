import Proofs.CoreArithmetic.AllDegreesFormPrimeExistsPred204
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart24

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

theorem core_arithmetic_prop_lem_1478 (h_step_hyp_58596 : IsCoreArithmeticEqPred2832) (ref : IsCoreArithmeticEqPred2534) (good : CombinatoricsGraphNs148)
    (polynomial_rings_ne_zero_of_matrix_abs_lem : CoreArithmeticNs3910) (top : CoreArithmeticNs2804)
    (wittSubspaceDef_534 : IsPrimeEqPred66) (small : IsPrimeEqPred110) (convex_measure_eq_lem_4730 : IsPrimeEqZeroPred4) (wittSubspaceDef_454 : IsLogPrimeEqZeroPred6)
    (core_arithmetic_exists_lem_1016 : IsLogPrimeExistsPred4) :
    IsExpAbsExistsPred8 := by
  intro A n ι _ _ K dep τ hK sh abs_ne_zero_lem_284 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, ideal_dvd_lem_2, clean⟩ := good K dep τ hK.num sh R abs_ne_zero_lem_284 M hc hM hM'
  obtain ⟨IsMatrixLinearLePred76, mv, matrix_linear_lt_lem_128, off⟩ := core_arithmetic_exists_lem_1016 K dep τ hK.num sh R q m hq
  have r := h_step_hyp_58596 K dep τ hK.num sh
  refine ⟨⟨q, R.IsConvexMeasureExistsPred2 q m, R.F, matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ, fun l => m * core_arithmetic_le_lem_14 K τ l, mv, hq.le,
    ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ 0).2.1, R.val_fld_3420, fun α => ⟨(r.kind.2 α ▸ (r.size (ArtinGaloisStruct12 K dep τ α)).1 :),
        (r.size _).2⟩, IsMatrixLinearLePred76, matrix_linear_lt_lem_128, fun z hz => (off z hz).2,
    (polynomial_rings_ne_zero_of_matrix_abs_lem K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        wittSubspaceDef_534 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, ideal_dvd_lem_2, fun ω hω hτ =>
        ⟨R.primePrimeDef_28 q m ω, ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ 0).2.1,
    convex_measure_eq_lem_4730 K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      wittSubspaceDef_454 K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure ArtinGaloisNs206 : Prop where
  val_fld_2900 : IsCoreArithmeticEqPred2106
  core_arithmetic_eq_lem_19088 : IsCoreArithmeticEqPred2034
  transfer : IsCoreArithmeticEqPred906
  val_fld_3620 : IsCoreArithmeticEqPred2202
  val_fld_4502 : IsCoreArithmeticEqPred412
  val_fld_6316 : IsCoreArithmeticEqPred912
  val_fld_3296 : IsCoreArithmeticEqPred1906
  val_fld_4566 : IsCoreArithmeticEqPred1944
  val_fld_444 : IsCoreArithmeticEqPred2834
  val_fld_5484 : IsCoreArithmeticEqPred570
  val_fld_5710 : IsCoreArithmeticEqPred982
  val_fld_742 : IsCoreArithmeticEqPred988
  val_fld_3890 : IsCoreArithmeticEqPred830
  val_fld_2560 : IsCoreArithmeticEqPred244
  combinatorics_graph_eq_lem_6272 : IsCoreArithmeticEqPred2920
  val_fld_5448 : IsCoreArithmeticEqPred870
  midpoint : IsCoreArithmeticEqPred2442
  val_fld_3450 : IsCoreArithmeticEqPred2400
  val_fld_3614 : IsCoreArithmeticEqPred458
  val_fld_3808 : IsCoreArithmeticEqPred316
  val_fld_6198 : IsCoreArithmeticEqPred2608

theorem core_arithmetic_prop_lem_122 (arith : ∃ A : MatrixLinearNs110, IsMatrixPrimeEqPred4 A) (extend : IsCoreArithmeticExistsPred510)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticEqPred1044) (h_step_hyp_9836 : ArtinGaloisNs1008)
    (matrix_linear_eq_lem_10748 : MatrixLinearStruct174) (h_step_hyp_61494 : CoreArithmeticStruct464)
    (level : IsLogCardExistsPred2) (matrix_linear_eq_lem_7804 : ArtinGaloisNs206)
    (st : WittSubspaceNs1034) : CoreArithmeticNs910 := by
  have val_fld_2900 : IsCoreArithmeticEqPred2042 := matrix_linear_eq_lem_7804.val_fld_2900 h_step_hyp_9836
  have core_arithmetic_eq_lem_19088 : WittSubspaceNs340 := matrix_linear_eq_lem_7804.core_arithmetic_eq_lem_19088
  have transfer : HeightTransfer := matrix_linear_eq_lem_7804.transfer val_fld_2900
  have val_fld_3620 : IsAbsSumEqZeroPred := matrix_linear_eq_lem_7804.val_fld_3620
  have val_fld_4502 : WittSubspaceNs398 := matrix_linear_eq_lem_7804.val_fld_4502
  have val_fld_6316 : IsCoreArithmeticMemPred48 := matrix_linear_eq_lem_7804.val_fld_6316
  have val_fld_3296 : CombinatoricsGraphNs1022 := matrix_linear_eq_lem_7804.val_fld_3296
  have val_fld_4566 : ConvexMeasureNs428 := matrix_linear_eq_lem_7804.val_fld_4566
  have val_fld_444 : CombinatoricsGraphNs330 := matrix_linear_eq_lem_7804.val_fld_444 val_fld_2900 transfer val_fld_4502
  have val_fld_5484 : CombinatoricsGraphNs726 := matrix_linear_eq_lem_7804.val_fld_5484 val_fld_2900 transfer val_fld_4502 val_fld_6316
  have val_fld_5710 : IsInjSumZmodNePred := matrix_linear_eq_lem_7804.val_fld_5710 val_fld_2900 core_arithmetic_eq_lem_19088
  have val_fld_742 : WittSubspaceNs660 := matrix_linear_eq_lem_7804.val_fld_742 val_fld_2900 val_fld_4502 val_fld_5710
  have val_fld_3890 : IsCoreArithmeticEqPred1860 := matrix_linear_eq_lem_7804.val_fld_3890 val_fld_2900 transfer val_fld_4502
  have val_fld_2560 : CoreArithmeticNs1316 := matrix_linear_eq_lem_7804.val_fld_2560
  have combinatorics_graph_eq_lem_6272 : IsCardExistsPred28 := matrix_linear_eq_lem_7804.combinatorics_graph_eq_lem_6272 val_fld_2900 transfer val_fld_2560
  have val_fld_5448 : CoreArithmeticNs3658 := matrix_linear_eq_lem_7804.val_fld_5448 transfer combinatorics_graph_eq_lem_6272
  have midpoint : CoreArithmeticNs142 := matrix_linear_eq_lem_7804.midpoint
  have val_fld_3450 : CoreArithmeticNs2028 := matrix_linear_eq_lem_7804.val_fld_3450 val_fld_4502 val_fld_6316
  have val_fld_3614 : CoreArithmeticStruct148 := matrix_linear_eq_lem_7804.val_fld_3614
  have val_fld_3808 : IsCardLePred136 := matrix_linear_eq_lem_7804.val_fld_3808
  have val_fld_6198 : IsPrimeExistsPred232 := matrix_linear_eq_lem_7804.val_fld_6198 h_step_hyp_9836
  have finish : CoreArithmeticNs94 := st.finish val_fld_2900 val_fld_3620 val_fld_4502 val_fld_6316
  have val_fld_1198 : CoreArithmeticNs3218 := st.val_fld_1198 val_fld_2900 val_fld_4502 val_fld_6316 val_fld_3296 finish
  have val_fld_478 : CombinatoricsGraphNs786 := st.val_fld_478 val_fld_2900 transfer val_fld_3296 val_fld_3450 finish
  have val_fld_3336 : CoreArithmeticNs2532 := st.val_fld_3336 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_4502 val_fld_6316 val_fld_3296 val_fld_5710
      val_fld_3614 finish
  have val_fld_6422 : WittSubspaceNs608 := st.val_fld_6422 val_fld_2900 val_fld_3620 val_fld_4502 val_fld_6316 val_fld_3296
      val_fld_5484 finish
  have val_fld_56 : CoreArithmeticNs1082 := st.val_fld_56 val_fld_2900 val_fld_6316 val_fld_3296 val_fld_4566 finish
  have val_fld_1156 : MatrixLinearNs1164 := st.val_fld_1156 matrix_linear_eq_lem_10748
  have core_arithmetic_eq_lem_12820 : IsCardDegSumExistsPred := st.core_arithmetic_eq_lem_12820
  have val_fld_5346 : IsMatrixDetNeZeroPred4 := st.val_fld_5346 core_arithmetic_eq_lem_12820
  have swapAt : IsCoreArithmeticIffPred104 := st.swapAt val_fld_4502 core_arithmetic_eq_lem_12820
  have val_fld_1600 : IsCoreArithmeticLePred190 := st.val_fld_1600 val_fld_4502 core_arithmetic_eq_lem_12820
  have matrix_linear_eq_lem_738 : CombinatoricsGraphNs226 := st.matrix_linear_eq_lem_738 val_fld_3296
  have val_fld_4264 : IsSumExistsPred148 := st.val_fld_4264 val_fld_2900 val_fld_742 core_arithmetic_eq_lem_12820
  have val_fld_5652 : WittSubspaceNs1018 := st.val_fld_5652 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_6316 val_fld_3296 val_fld_444 val_fld_3620
      swapAt val_fld_4264
  have val_fld_102 : IsPrimeSumLePred := st.val_fld_102
  have val_fld_5614 : CombinatoricsGraphNs724 := st.val_fld_5614 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_4502 val_fld_6316 val_fld_3296
      val_fld_444
    val_fld_3620 val_fld_3614 finish core_arithmetic_eq_lem_12820 val_fld_1600 val_fld_4264 val_fld_5652 val_fld_102
  have val_fld_2782 : CoreArithmeticNs2100 := st.val_fld_2782 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_6316 val_fld_3296 val_fld_444
      val_fld_3620 finish
    core_arithmetic_eq_lem_12820 swapAt val_fld_4264 val_fld_5652 val_fld_102
  have val_fld_858 : IsMatrixDetCardNeZeroPred := st.val_fld_858 val_fld_2900 val_fld_6316 val_fld_3296 finish val_fld_1198 val_fld_478
      core_arithmetic_eq_lem_12820 val_fld_5346
  have val_fld_1206 : IsExpCardAbsExistsPred := st.val_fld_1206 core_arithmetic_eq_lem_19088 val_fld_1198 val_fld_6422 core_arithmetic_eq_lem_12820 matrix_linear_eq_lem_738
      val_fld_2782 val_fld_858
  have val_fld_2132 : IsLogLePred68 := st.val_fld_2132 val_fld_1198 val_fld_478 val_fld_3336 val_fld_6422 val_fld_56
  have val_fld_1980 : IsCoreArithmeticLePred440 := st.val_fld_1980 val_fld_1198 val_fld_2132
  have val_fld_2434 : IsCardSumLePred10 := st.val_fld_2434 val_fld_1198 core_arithmetic_eq_lem_12820 matrix_linear_eq_lem_738 val_fld_5614 val_fld_858
  have val_fld_2054 : IsCoreArithmeticLePred408 := st.val_fld_2054 val_fld_2434 val_fld_1206 val_fld_858
  have val_fld_1384 : IsCardExistsPred52 := st.val_fld_1384 core_arithmetic_eq_lem_19088 core_arithmetic_eq_lem_12820 matrix_linear_eq_lem_738 val_fld_2782 val_fld_1206
      val_fld_2054
    val_fld_858
  have core_arithmetic_eq_lem_6156 : CoreArithmeticNs1654 := st.core_arithmetic_eq_lem_6156 transfer
  have val_fld_5506 : WittSubspaceNs928 := st.val_fld_5506 val_fld_2900 transfer val_fld_4502 val_fld_6316 val_fld_3890 core_arithmetic_eq_lem_6156
  have val_fld_6054 : CombinatoricsGraphNs776 := st.val_fld_6054
  have val_fld_5122 : CoreArithmeticNs2440 := st.val_fld_5122 val_fld_2900 val_fld_4502 val_fld_5506 val_fld_6054
  have val_fld_1808 : IsCoreArithmeticIffPred46 := st.val_fld_1808 val_fld_5506 val_fld_6054
  have val_fld_4644 : CoreArithmeticNs1594 := st.val_fld_4644 val_fld_3296
  have val_fld_2834 : IsAbsEqZeroPred4 := st.val_fld_2834 val_fld_2900 val_fld_3620 val_fld_6316 val_fld_444 core_arithmetic_eq_lem_6156
  have val_fld_2424 : IsPrimeLePred4 := st.val_fld_2424
  have val_fld_6108 : IsCardSumExistsPred18 := st.val_fld_6108 val_fld_2900 val_fld_4502 val_fld_6316 val_fld_5484 val_fld_6054
  have val_fld_1136 : CoreArithmeticNs420 := st.val_fld_1136 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_6316 val_fld_742
  have val_fld_5904 : CoreArithmeticNs2080 := st.val_fld_5904 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 val_fld_1136
  have val_fld_4530 : CoreArithmeticNs2218 := st.val_fld_4530 val_fld_2900 transfer val_fld_6316 val_fld_3450 core_arithmetic_eq_lem_6156
  have card_eq_lem_300 : ConvexMeasureNs2000 := st.card_eq_lem_300 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_4644 val_fld_2834 val_fld_4530
  have upperBound : IsLogPrimeEqZeroPred := st.upperBound
  have lin_indep_eq_lem_20 : IsLogPrimeEqZeroPred2 := st.lin_indep_eq_lem_20
  have val_fld_5784 : IsCoreArithmeticEqPred2832 := st.val_fld_5784
  have val_fld_3430 : CoreArithmeticNs600 := st.val_fld_3430 val_fld_5784
  have val_fld_3550 : IsCoreArithmeticEqPred3006 := st.val_fld_3550 val_fld_3620 val_fld_5784
  have val_fld_2290 : IsCoreArithmeticExistsPred104 := st.val_fld_2290 val_fld_3620 val_fld_5784 val_fld_3550
  have val_fld_6220 : IsCoreArithmeticEqPred2534 := st.val_fld_6220 val_fld_5784 val_fld_6108 val_fld_5122 card_eq_lem_300
  have matrix_linear_eq_lem_9562 : CombinatoricsGraphNs148 := st.matrix_linear_eq_lem_9562 val_fld_2900 transfer val_fld_5784 core_arithmetic_eq_lem_6156 val_fld_5904
  have val_fld_3934 : CoreArithmeticNs376 := st.val_fld_3934 val_fld_5784 val_fld_2424
  have val_fld_4674 : CoreArithmeticNs3910 := st.val_fld_4674 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4644 val_fld_2834
      val_fld_2424 val_fld_3934
  have val_fld_1302 : ConvexMeasureNs1380 := st.val_fld_1302 val_fld_2900 val_fld_5784 val_fld_3430 val_fld_4644
  have core_arithmetic_eq_lem_15676 : CoreArithmeticNs2754 := st.core_arithmetic_eq_lem_15676 midpoint val_fld_3550
  have val_fld_4844 : CoreArithmeticNs3960 := st.val_fld_4844 val_fld_4674 core_arithmetic_eq_lem_15676
  have val_fld_4268 : CoreArithmeticNs2804 := st.val_fld_4268 val_fld_3890 val_fld_5448 core_arithmetic_eq_lem_6156 val_fld_4674 val_fld_1302
      val_fld_4844
  have val_fld_6326 : IsPrimeEqPred66 := st.val_fld_6326 val_fld_5784 val_fld_3550 val_fld_2290 val_fld_5122 val_fld_4644 val_fld_2834
  have val_fld_2708 : IsPrimeEqPred110 := st.val_fld_2708 val_fld_5784 val_fld_3430 val_fld_4644 val_fld_4674
  have val_fld_1636 : IsPrimeEqZeroPred4 := st.val_fld_1636 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4644 val_fld_2834
  have val_fld_3966 : IsLogPrimeEqZeroPred6 := st.val_fld_3966 val_fld_5784 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834
  have val_fld_2994 : IsLogPrimeExistsPred4 := st.val_fld_2994 val_fld_5784 val_fld_3430 val_fld_4644
  have val_fld_1210 : IsCoreArithmeticEqPred2492 := st.val_fld_1210 val_fld_4502 val_fld_6054
  have val_fld_2398 : IsCoreArithmeticLePred252 := st.val_fld_2398 val_fld_3890 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506
      val_fld_4644 val_fld_2834
  have val_fld_1332 : IsCoreArithmeticExistsPred324 := st.val_fld_1332 val_fld_3890 core_arithmetic_eq_lem_6156 val_fld_5506
  have val_fld_408 : IsCoreArithmeticEqPred652 := st.val_fld_408 val_fld_5784 val_fld_3550 val_fld_6108 val_fld_5506 val_fld_4644 val_fld_2834 core_arithmetic_eq_lem_6156
      val_fld_1332
  have val_fld_4656 : IsAbsLePred196 := st.val_fld_4656 val_fld_2900 val_fld_4502 val_fld_6316 core_arithmetic_eq_lem_6156
  have val_fld_1890 : IsCoreArithmeticLePred462 := st.val_fld_1890 val_fld_2900
  have val_fld_5810 : CoreArithmeticNs3946 := st.val_fld_5810 val_fld_2900 val_fld_5784 val_fld_4644 val_fld_1890
  have val_fld_5406 : IsCoreArithmeticLePred316 := st.val_fld_5406 val_fld_5506 val_fld_6054 val_fld_1808 val_fld_4656 val_fld_1890
  have val_fld_6156 : CoreArithmeticNs2574 := st.val_fld_6156 val_fld_2900 val_fld_1210 val_fld_5810 val_fld_5406
  have val_fld_402 : IsCoreArithmeticEqZeroPred16 := st.val_fld_402 val_fld_3890 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_6156 upperBound
  have corner : IsCoreArithmeticExistsPred8 := st.corner val_fld_3620 val_fld_5784 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834
  have val_fld_2090 : CoreArithmeticNs964 := st.val_fld_2090 val_fld_3890 core_arithmetic_eq_lem_6156 val_fld_6054 val_fld_6156
  have val_fld_5162 : IsCoreArithmeticEqPred2654 := st.val_fld_5162 val_fld_6054 val_fld_5810 val_fld_5406
  have congruence : CoreArithmeticNs122 := st.congruence core_arithmetic_eq_lem_19088 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_6054 val_fld_1808 val_fld_1136
      val_fld_2398
    val_fld_4656 val_fld_5810 val_fld_5406
  have liouville : Liouville := st.liouville val_fld_5784 val_fld_5506 val_fld_6054 val_fld_1808 val_fld_4644 val_fld_2834
      lin_indep_eq_lem_20
    val_fld_6156 val_fld_402 corner
  have reduction : MatrixLinearNs112 := st.reduction val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_5784 val_fld_4644 val_fld_5810
      val_fld_5406
  have val_fld_6580 : CoreArithmeticNs2742 := st.val_fld_6580
  have val_fld_4702 : CoreArithmeticNs648 := st.val_fld_4702
  have val_fld_3388 : CoreArithmeticLawsNs6 := st.val_fld_3388 core_arithmetic_eq_lem_19088 val_fld_6580
  have val_fld_4408 : WittSubspaceNs246 := st.val_fld_4408 val_fld_6054
  have h_step_hyp_37960 : IsExpAbsExistsPred8 := core_arithmetic_prop_lem_1478 val_fld_5784 val_fld_6220 matrix_linear_eq_lem_9562 val_fld_4674
      val_fld_4268 val_fld_6326
    val_fld_2708 val_fld_1636 val_fld_3966 val_fld_2994
  have val_fld_1788 : WittSubspaceNs478 := st.val_fld_1788 val_fld_6580 val_fld_4702 val_fld_4408 h_step_hyp_37960
      val_fld_408
    val_fld_2090 val_fld_5162 congruence liouville reduction val_fld_3388
  have val_fld_1056 : CoreArithmeticStruct116 := st.val_fld_1056
  have val_fld_1744 : IsCardLePred26 := st.val_fld_1744 val_fld_3808
  have val_fld_5556 : IsExpLePred20 := st.val_fld_5556
  have val_fld_1550 : IsCoreArithmeticEqPred94 := st.val_fld_1550 val_fld_5556
  have val_fld_2718 : IsCoreArithmeticMemPred32 := st.val_fld_2718 h_step_hyp_9836 val_fld_1744 val_fld_5556
  have val_fld_296 : IsCoreArithmeticEqPred722 := st.val_fld_296 val_fld_5556 val_fld_1550 val_fld_2718 val_fld_1980
  have val_fld_224 : CoreArithmeticNs1764 := st.val_fld_224 core_arithmetic_eq_lem_19088 val_fld_5556
  have val_fld_1880 : IsCoreArithmeticEqPred468 := st.val_fld_1880 val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_6316 val_fld_1198 val_fld_1384 val_fld_5556
      val_fld_1550
    val_fld_2718 val_fld_296
  intro F _ _ T s m J hyp one matrix_eq_zero_lem_168
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := convex_measure_eq_lem_2980 A₀
  obtain ⟨B, dg, core_arithmetic_eq_lem_20108⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.CoreArithmeticNs3364.core_arithmetic_le_lem_5446 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := val_fld_1056 F T.n m J n0 nm matrix_eq_zero_lem_168
  obtain ⟨G⟩ := h_step_hyp_61494 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := val_fld_1156 F
  obtain ⟨s₁, s₂⟩ := val_fld_1744 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : ConvexMeasureReductionNs := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, matrix_linear_eventually_lem_124⟩ := val_fld_6198 (A := A) S₀ ξ (witt_subspace_eq_of_mvpoly_poly_lem_350 A) (S₀.prop_fld_2326.trans num.ackermannBound.2.1) cont
  have pre : CoreArithmeticNs228 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, matrix_linear_mem_of_mvpoly_poly_lem_134, matrix_linear_eventually_lem_124, sizes, core_arithmetic_eq_lem_20108⟩
  exact val_fld_1788 (A := A) T (coreArithmeticDef_2936 S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨val_fld_224 pre, (val_fld_1880 pre).1, (val_fld_1880 pre).2⟩ hyp one rfl tol

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
