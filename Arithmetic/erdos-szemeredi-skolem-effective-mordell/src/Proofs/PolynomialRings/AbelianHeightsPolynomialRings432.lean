module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3484
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic514
public import Proofs.PolynomialRings.AbelianHeightsMatrixExistsPred48
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart3
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
public import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero
public import Proofs.PolynomialRings.AbelianHeightsInjLe36
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart71
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart9
public import Proofs.PolynomialRings.AbelianHeightsPrimeNeZero
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart15
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart41
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrixEq518
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesInjPart2
public import Proofs.SchemesCurves.AbelianHeightsSeparableInj2
public import Proofs.ConvexMeasure.AbelianHeightsMatrixDerivExists
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart7
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart25
public import Proofs.PolynomialRings.AbelianHeightsExpAbsEq
public import Proofs.PolynomialRings.AbelianHeightsInjLe12
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMem
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart5
public import Proofs.CoreArithmetic.AbelianHeightsMatrixEq1478
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearMatrixPart3
public import Proofs.CoreArithmetic.AbelianHeightsNormSumLe
public import Proofs.PolynomialRings.AbelianHeightsMatrix178
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart4
public import Proofs.CoreArithmetic.AbelianHeightsMatrix520
public import Proofs.ArtinGalois.AbelianHeightsRootsMvpolyPolyMvpoly
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbs
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738
public import Proofs.PolynomialRings.AbelianHeightsSchemesCurvesIff
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart8
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyAnalytic
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart70
public import Proofs.CoreArithmetic.AbelianHeightsMatrix548
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart3
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart6
public import Proofs.ArtinGalois.AbelianHeightsLiftArtinGaloisEq
public import Proofs.MatrixLinear.AbelianHeightsFunctionsMatrixLinearEq
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixIffMvpoly

@[expose] public section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

theorem polynomial_rings_prop_lem_432
    (h_step_hyp_13032 : IsMatrixDetNeZeroPred2) (hMul : IsMatrixMemPred) (cardDef_78 : IsMatrixExistsPred96)
    (h_step_hyp_30342 : MatrixStruct12) (h_eq_hyp_8652 : IsDiffOnDiffMatrixEqPred)
    (h_step_hyp_15452 : IsSchemesCurvesEqPred54) (hQP : IsMatrixEqPred70) (hB : IsMatrixLtPred48)
    (h_step_hyp_41702 : IsMatrixLinearEqPred538) (h_step_hyp_9352 : IsMatrixLinearEqPred1036) (h_step_hyp_27106 : IsMatrixLinearEqPred1248)
    (h_step_hyp_49488 : IsDiffMatrixExistsPred16) (h_step_hyp_44908 : IsCoreArithmeticEqPred1462)
    (h_step_hyp_4306 : IsCoreArithmeticEqPred2680) (h_step_hyp_49848 : IsDiffMatrixEqPred4)
    (h_step_hyp_9578 : IsDiffMatrixExistsPred) (h_step_hyp_38562 : IsMatrixLinearEqPred1530)
    (h_step_hyp_56886 : IsCoreArithmeticEqPred110) (h_step_hyp_20206 : IsMatrixExistsPred218) (h_step_hyp_19804 : IsMatrixEqPred32)
    (h_step_hyp_31112 : IsPolynomialRingsExistsPred246) (h_step_hyp_62912 : IsMatrixNeZeroPred6) (hInj : IsMatrixExistsPred136)
    (h_step_hyp_1060 : IsLinIndepMatrixDerivLePred) (h_step_hyp_10650 : IsMvpolyPolyMatrixExistsPred134) (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred166)
    (h_step_hyp_54214 : IsMatrixExistsPred222) (h_step_hyp_15136 : MvpolyPolyIdealStruct38)
    (h_step_hyp_44906 : IsPolynomialRingsExistsPred370) : IsSchemesCurvesExistsPred66 := by
  have hE := h_step_hyp_41702 h_step_hyp_10650 h_step_hyp_62912 h_step_hyp_5954
  have h_step_hyp_58680 := h_step_hyp_9352 hInj h_step_hyp_1060 h_step_hyp_62912
  have h_step_hyp_9386 := h_step_hyp_27106 hQP hInj
  have matrix_eq_zero_lem_168 := h_step_hyp_44908 hQP h_step_hyp_62912 (h_step_hyp_4306 h_step_hyp_49848 h_step_hyp_62912 hInj hQP h_step_hyp_9578)
  have hS := h_step_hyp_56886 h_step_hyp_54214 (h_step_hyp_38562 h_step_hyp_62912)
  have h_step_hyp_23672 := h_step_hyp_15452 h_eq_hyp_8652
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := core_arithmetic_lt_lem_408 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    core_arithmetic_lt_lem_542 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 h_step_hyp_13032 hMul h_step_hyp_19804 h_step_hyp_20206 g
  obtain ⟨M₃, h_eq_hyp_1848, h4, h_exists_hyp_148⟩ := h_step_hyp_44906 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM log_height_le_lem_26 => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ log_height_le_lem_26)
  · exact core_arithmetic_prop_lem_3484 g M hMul cardDef_78 h_step_hyp_30342
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ log_height_le_lem_26))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ log_height_le_lem_26
    refine ⟨?_, fun s hs => h_step_hyp_15136 _ (mvpolyPolyIdealDef_90 g M) _ (h_step_hyp_23672 g M) (h_exists_hyp_148 M hM h3 s hs)⟩
    choose u hu hnot using h_step_hyp_31112 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := (h_step_hyp_23672 g M).prod_mem_iff.mp hmem
    exact hnot v core_arithmetic_eq_lem_15176

theorem polynomial_rings_prop_lem_1230 (h_step_hyp_62912 : IsMatrixNeZeroPred6) (hInj : IsMatrixExistsPred136)
    (h_step_hyp_1060 : IsLinIndepMatrixDerivLePred) (h_step_hyp_10650 : IsMvpolyPolyMatrixExistsPred134) (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred166)
    (h_step_hyp_9352 : IsMatrixLinearEqPred1036) (h_step_hyp_54214 : IsMatrixExistsPred222)
    (h_step_hyp_15136 : MvpolyPolyIdealStruct38) (h_step_hyp_44906 : IsPolynomialRingsExistsPred370) : IsSchemesCurvesExistsPred66 :=
  polynomial_rings_prop_lem_432 matrix_linear_eq_lem_12644 matrix_linear_eq_lem_7896
    matrix_eq_lem_248 abs_eq_lem_372 matrix_linear_eq_lem_12670
    mvpoly_poly_mem_lem_270 core_arithmetic_eq_lem_23976 core_arithmetic_eq_lem_6226
    polynomial_rings_eq_lem_7358 h_step_hyp_9352 core_arithmetic_ne_zero_lem_510 core_arithmetic_eq_lem_24646
    core_arithmetic_eq_lem_17494 core_arithmetic_ne_zero_lem_114 matrix_linear_eq_lem_3716
    convex_measure_eq_lem_4632 core_arithmetic_eq_lem_25292 core_arithmetic_eq_lem_24514
    polynomial_rings_eq_lem_7206 core_arithmetic_eq_lem_7184 polynomial_rings_eq_lem_4276 h_step_hyp_62912 hInj h_step_hyp_1060 h_step_hyp_10650
    h_step_hyp_5954 h_step_hyp_54214 h_step_hyp_15136 h_step_hyp_44906

theorem polynomial_rings_eq_lem_6984 : IsPrimeEqPred76 :=
  mvpoly_poly_mem_lem_270 matrix_linear_eq_lem_12670

theorem polynomial_rings_lt_lem_222 : IdealInjStruct :=
  ideal_eq_lem_446 schemes_curves_eq_lem_1434

theorem polynomial_rings_prop_lem_1716 (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : IsMvpolyPolyMatrixEqPred16 g M hM :=
  core_arithmetic_prop_lem_514 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
    complex_analytic_eq_lem_132 matrix_linear_eq_lem_5516 core_arithmetic_eq_lem_23976 h_step_hyp_1060
    h_step_hyp_44092 polynomial_rings_eq_lem_5240 polynomial_rings_exists_lem_462 polynomial_rings_eq_lem_6808
    sum_exists_lem_226 g M hM h2

theorem polynomial_rings_prop_lem_1736 (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : IsMvpolyPolyMatrixExistsPred18 g M hM :=
  core_arithmetic_prop_lem_820 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
    complex_analytic_eq_lem_132 matrix_linear_eq_lem_5516 core_arithmetic_eq_lem_23976 h_step_hyp_1060
    h_step_hyp_44092 polynomial_rings_eq_lem_5240 polynomial_rings_exists_lem_462 polynomial_rings_eq_lem_6808
    sum_exists_lem_226 complex_analytic_eq_lem_480 prime_eq_lem_260
    g M hM h2

theorem polynomial_rings_eq_lem_1484
    (h_step_hyp_17296 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (h_step_hyp_57946 : IsMatrixExistsPred48) (h_step_hyp_62912 : IsMatrixNeZeroPred6) (hInj : IsMatrixExistsPred136)
    (h_step_hyp_1060 : IsLinIndepMatrixDerivLePred) (h_step_hyp_10650 : IsMvpolyPolyMatrixExistsPred134) (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred166)
    (h_step_hyp_9352 : IsMatrixLinearEqPred1036) (h_step_hyp_54214 : IsMatrixExistsPred222) :
    IsMatrixLinearExistsPred394 :=
  polynomial_rings_eq_lem_6504 (core_arithmetic_eq_lem_16820 (core_arithmetic_eq_lem_25292 h_step_hyp_62912))
    h_step_hyp_17296
    (fun g => core_arithmetic_lt_lem_408 core_arithmetic_eq_lem_6226
      (polynomial_rings_eq_lem_7358 h_step_hyp_10650 h_step_hyp_62912 h_step_hyp_5954) (h_step_hyp_9352 hInj h_step_hyp_1060 h_step_hyp_62912)
      (core_arithmetic_ne_zero_lem_510 core_arithmetic_eq_lem_23976 hInj) core_arithmetic_eq_lem_24646 hInj
      (core_arithmetic_eq_lem_17494 core_arithmetic_eq_lem_23976 h_step_hyp_62912
        (core_arithmetic_ne_zero_lem_114 matrix_linear_eq_lem_3716 h_step_hyp_62912 hInj
          core_arithmetic_eq_lem_23976 convex_measure_eq_lem_4632))
      (core_arithmetic_eq_lem_24514 h_step_hyp_54214 (core_arithmetic_eq_lem_25292 h_step_hyp_62912)) g)
    h_step_hyp_57946 (polynomial_rings_eq_lem_5820 polynomial_rings_eq_lem_5868)

theorem polynomial_rings_prop_lem_850 (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (h_step_hyp_54766 : IsMatrixLinearExistsPred394) : IsMvpolyPolyMatrixExistsPred118 :=
  core_arithmetic_prop_lem_2952 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
    complex_analytic_eq_lem_132 matrix_linear_eq_lem_5516 core_arithmetic_eq_lem_23976 h_step_hyp_1060
    h_step_hyp_44092 polynomial_rings_eq_lem_5240 polynomial_rings_exists_lem_462 polynomial_rings_eq_lem_6808
    sum_exists_lem_226 artin_galois_eq_lem_3476 h_step_hyp_54766

theorem polynomial_rings_prop_lem_426
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      IsMvpolyPolyMatrixEqPred2 g M hM ∧ IsMvpolyPolyMatrixEqPred6 g M hM) : IsMvpolyPolyMatrixExistsPred104 :=
  polynomial_rings_eq_lem_4694 h

end Arithmetic2.AbelianHeights
