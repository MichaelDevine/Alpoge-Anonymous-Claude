import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart62
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEq
import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalytic104
import Proofs.SchemesCurves.AbelianHeightsCoeffEq716
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic654
import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrix
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic1778Part2
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart76
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLt
import Proofs.PolynomialRings.AbelianHeightsPolynomialRings432
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart39
import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart18
import Proofs.ArtinGalois.AbelianHeightsCombinatoricsGraph96
import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart9
import Proofs.CoreArithmetic.AbelianHeightsSumEq2124
import Proofs.MatrixLinear.AbelianHeightsAnalyticDetSumEq
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
import Proofs.ArtinGalois.AbelianHeightsRealizeMvpolyPoly624
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNe
import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix
import Proofs.SchemesCurves.AbelianHeightsTransportSchemesCurves474Part2
import Proofs.SchemesCurves.AbelianHeightsPolynomialRingsNe
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsMem
import Proofs.ArtinGalois.AbelianHeightsInj104
import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart2
import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalyticMem
import Proofs.AbelianHeights.PrimeSpectrumAbs
import Proofs.MatrixLinear.AbelianHeightsSum390
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRings1450
import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEq
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs2522

theorem core_arithmetic_lt_lem_848 : IsMatrixLinearExistsPred638 ∧
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM :=
  core_arithmetic_lt_lem_644 CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.1 core_arithmetic_eq_lem_3750
    CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.2.1 WittSubspaceNs1154.core_arithmetic_eq_lem_19734 WittSubspaceNs1154.core_arithmetic_eq_lem_11458
    WittSubspaceNs1154.witt_subspace_eq_lem_2032 WittSubspaceNs1154.witt_subspace_eq_lem_2102
    WittSubspaceNs1154.witt_subspace_eq_lem_3498 polynomial_rings_eq_lem_7242
    core_arithmetic_eq_lem_11774

theorem core_arithmetic_eq_lem_14574 : IsAbelianHeightsExistsPred248 :=
  polynomial_rings_eq_lem_6038 core_arithmetic_eq_lem_8344

theorem core_arithmetic_eq_lem_7568 : IsMvpolyPolyMatrixExistsPred146 := fun g N hN h2 =>
  ⟨CoreArithmeticNs2522.wittSubspaceDef_174 g N, by unfold CoreArithmeticNs2522.wittSubspaceDef_174; positivity,
    fun _ h _ _ => CoreArithmeticNs2522.complex_analytic_eq_of_mvpoly_poly_lem_18 h hN.ne' (even_iff_two_dvd.mpr h2)⟩

theorem core_arithmetic_eq_lem_17254 : IsMvpolyPolyMatrixExistsPred12 :=
  polynomial_rings_eq_lem_772 core_arithmetic_eq_lem_7568

theorem core_arithmetic_eq_lem_17220 : MatrixDetStruct46 :=
  core_arithmetic_prop_lem_3580 CoreArithmeticNs2522.schemes_curves_ne_zero_lem_36
    schemes_curves_eq_lem_1900
    (schemes_curves_eq_lem_3030 CoreArithmeticNs2522.schemes_curves_ne_zero_lem_36)
    (schemes_curves_eq_lem_1214 (schemes_curves_eq_lem_166
      (schemes_curves_eq_lem_1642 schemes_curves_eq_lem_234
        (schemes_curves_eq_lem_2792 schemes_curves_eq_lem_234
          schemes_curves_eq_lem_3504)
        (schemes_curves_eq_lem_2088 core_arithmetic_eq_lem_6956
          schemes_curves_eq_lem_2742))))

theorem core_arithmetic_eq_lem_16390 : IsMatrixLtPred50 :=
  artin_galois_eq_lem_6478 matrix_linear_eq_lem_8244 polynomial_rings_eq_lem_810
    mvpoly_poly_matrix_exists_lem_16 core_arithmetic_eq_lem_17220 CoreArithmeticNs2522.schemes_curves_exists_lem_4
    core_arithmetic_eq_lem_5536 schemes_curves_eq_lem_956

theorem core_arithmetic_eq_lem_22028 : IsMatrixLtPred12 :=
  ideal_eq_lem_8 matrix_linear_eq_lem_8244 polynomial_rings_eq_lem_3892
    core_arithmetic_eq_lem_17220 CoreArithmeticNs2522.schemes_curves_exists_lem_4 schemes_curves_eq_lem_956

theorem core_arithmetic_eq_lem_14182 : IsPrimeSpectrumFinrankMatrixExistsPred2 := CoreArithmeticNs2522.artin_galois_ne_zero_lem_266

theorem core_arithmetic_eq_lem_17152 : IsMvpolyPolyMatrixExistsPred130 :=
  witt_subspace_prop_lem_700 core_arithmetic_eq_lem_14574 convex_measure_eq_lem_7588 diff_eq_lem_64
    convex_measure_eq_lem_4018 artin_galois_eq_lem_4254
    convex_measure_eq_lem_2368 schemes_curves_eq_lem_3632
    artin_galois_eq_lem_6680 artin_galois_eq_lem_9372
    (witt_subspace_prop_lem_280 artin_galois_eq_lem_864 artin_galois_eq_lem_10044
      core_arithmetic_prop_lem_3686 artin_galois_eq_lem_10132
      matrix_linear_eq_lem_12656 artin_galois_eq_lem_788
      artin_galois_eq_lem_2316 prime_eq_lem_128
      coeff_mem_lem_126 artin_galois_eq_lem_828 artin_galois_eq_lem_9722
      schemes_curves_eq_lem_4040)
    val_iff_lem_360 schemes_curves_eq_lem_2848 witt_subspace_eq_lem_3310
    core_arithmetic_eq_lem_7962 convex_measure_eq_lem_6860 mvpoly_poly_exists_lem_62
    core_arithmetic_eq_lem_11930

theorem core_arithmetic_prop_lem_280 (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_le_hyp_4390 : IsMvpolyPolyMatrixExistsPred30) :
    IsMvpolyPolyMatrixExistsPred140 := by
  have h_eq_hyp_1110 := complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
  have h_step_hyp_32752 := matrix_linear_eq_lem_2038 matrix_linear_eq_lem_6734 h_eq_hyp_1110
  have h_step_hyp_1060 : IsMatrixDetDerivExistsPred := core_arithmetic_eq_lem_17570 WittSubspaceNs1154.witt_subspace_eq_lem_2102
  have h_step_hyp_26658 : IsMvpolyPolyMatrixExistsPred118 := polynomial_rings_prop_lem_850 WittSubspaceNs1154.witt_subspace_eq_lem_2102
    matrix_linear_ne_zero_lem_318 polynomial_rings_eq_lem_7242
  have h_step_hyp_9082 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      IsMvpolyPolyMatrixEqPred4 g M hM := fun g =>
    ⟨2, two_pos, fun M hM hd => CoreArithmeticNs2522.polynomial_rings_ne_zero_lem_334 hM (even_iff_two_dvd.mpr hd)⟩
  have h_step_hyp_35448 := polynomial_rings_eq_lem_1336 core_arithmetic_exists_lem_246 h_step_hyp_9082
    matrix_linear_eq_lem_6734 h_eq_hyp_1110 h_step_hyp_1060 h_step_hyp_32752
  exact core_arithmetic_prop_lem_860
    (core_arithmetic_prop_lem_336 convex_measure_eq_lem_7588 polynomial_rings_eq_lem_3950
      core_arithmetic_eq_lem_3930
      (schemes_curves_prop_lem_882 convex_measure_eq_lem_7588 matrix_linear_eq_lem_6734
        convex_measure_eq_lem_4448 h_step_hyp_1060 core_arithmetic_eq_lem_17254 h_step_hyp_26658 h_step_hyp_52250 h_step_hyp_35448
        complex_analytic_eq_lem_360 matrix_linear_eq_lem_2038 artin_galois_eq_lem_1522
        complex_analytic_eq_lem_768 polynomial_rings_eq_lem_1660
        artin_galois_eq_lem_136 core_arithmetic_eq_lem_6126)
      schemes_curves_eq_lem_3402 polynomial_rings_eq_lem_982
      (fun g => schemes_curves_eq_lem_1832 (g := g))
      (fun g => AbelianHeightsNs168.artin_galois_eq_lem_6652 (g := g)))
    h_le_hyp_4390 (fun g => abelian_heights_eq_lem_3066 (g := g))

theorem core_arithmetic_prop_lem_3202 (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_le_hyp_4390 : IsMvpolyPolyMatrixExistsPred30)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) : IsMvpolyPolyMatrixExistsPred86 :=
  core_arithmetic_prop_lem_2474 core_arithmetic_lt_lem_848.2 core_arithmetic_lt_lem_848.1 core_arithmetic_eq_lem_14574
    core_arithmetic_eq_lem_17254 (core_arithmetic_prop_lem_280 h_step_hyp_52250 h_le_hyp_4390) h_step_hyp_33476

theorem core_arithmetic_prop_lem_1836 (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_le_hyp_4390 : IsMvpolyPolyMatrixExistsPred30)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (h_mem_hyp_3848 : IsPrimeSpectrumIdealNormIdealNeZeroPred) : IsPrimeSpectrumExistsPred6 :=
  core_arithmetic_prop_lem_3840 core_arithmetic_lt_lem_848.2 core_arithmetic_lt_lem_848.1 core_arithmetic_eq_lem_14574
    core_arithmetic_eq_lem_17254 (core_arithmetic_prop_lem_280 h_step_hyp_52250 h_le_hyp_4390) h_step_hyp_33476 h_mem_hyp_3848 core_arithmetic_eq_lem_14182
    core_arithmetic_eq_lem_16390 core_arithmetic_eq_lem_22028

theorem core_arithmetic_prop_lem_1348 (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_le_hyp_4390 : IsMvpolyPolyMatrixExistsPred30)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (h_mem_hyp_3848 : IsPrimeSpectrumIdealNormIdealNeZeroPred) : IsPrimeSpectrumEqPred8 :=
  core_arithmetic_prop_lem_230 core_arithmetic_lt_lem_848.2 core_arithmetic_lt_lem_848.1 core_arithmetic_eq_lem_14574
    core_arithmetic_eq_lem_17254 (core_arithmetic_prop_lem_280 h_step_hyp_52250 h_le_hyp_4390) h_step_hyp_33476 h_mem_hyp_3848 core_arithmetic_eq_lem_14182
    core_arithmetic_eq_lem_16390 core_arithmetic_eq_lem_22028

theorem core_arithmetic_eq_lem_17630 : IsMvpolyPolyMatrixExistsPred60 := by
  intro g
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := witt_subspace_exists_lem_110 core_arithmetic_eq_lem_14574 convex_measure_eq_lem_7588
    diff_eq_lem_64
    (convex_measure_eq_lem_2368 convex_measure_eq_lem_4018
      artin_galois_eq_lem_4254)
    schemes_curves_eq_lem_3632 artin_galois_eq_lem_6680 artin_galois_eq_lem_9372
    (witt_subspace_prop_lem_280 artin_galois_eq_lem_864 artin_galois_eq_lem_10044
      core_arithmetic_prop_lem_3686 artin_galois_eq_lem_10132
      matrix_linear_eq_lem_12656 artin_galois_eq_lem_788
      artin_galois_eq_lem_2316 prime_eq_lem_128
      coeff_mem_lem_126 artin_galois_eq_lem_828 artin_galois_eq_lem_9722
      schemes_curves_eq_lem_4040)
    val_iff_lem_360 schemes_curves_eq_lem_2848 witt_subspace_eq_lem_3310
    core_arithmetic_eq_lem_7962 convex_measure_eq_lem_6860 mvpoly_poly_exists_lem_62
    core_arithmetic_eq_lem_11930 g
  refine ⟨M₀, h_step_hyp_8892, fun M hM hd => ?_⟩
  obtain ⟨N, b, N₁, hN, -, h_step_hyp_55808, hloc⟩ := h M hM hd
  refine ⟨N, N₁, hN, h_step_hyp_55808, fun τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, -⟩ := hloc τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin⟩

theorem core_arithmetic_lt_lem_462 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    IsMvpolyPolyMatrixExistsPred8 g M hM := fun g =>
  ⟨polynomialRingsDef_48 g, matrix_exists_lem_288 g, fun M hM hd =>
    complex_analytic_eq_lem_588 g M hM (polynomial_rings_prop_lem_82 hM hd)⟩

theorem core_arithmetic_prop_lem_950 (hD : IsMvpolyPolyMatrixExistsPred96) (hT : IsMatrixCardExistsPred6)
    (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8) (hK : IsMatrixEqPred26)
    (hO : IsMatrixExistsPred46) : IsMvpolyPolyMatrixExistsPred104 :=
  core_arithmetic_prop_lem_1778 hD hT hG matrix_eq_zero_lem_168 hK hO matrix_linear_eq_lem_6734
    (polynomial_rings_prop_lem_850 WittSubspaceNs1154.witt_subspace_eq_lem_2102 matrix_linear_ne_zero_lem_318
      polynomial_rings_eq_lem_7242)
    (core_arithmetic_eq_lem_17570 WittSubspaceNs1154.witt_subspace_eq_lem_2102)

theorem core_arithmetic_prop_lem_3452 (hD : IsMvpolyPolyMatrixExistsPred96) (hT : IsMatrixCardExistsPred6)
    (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8) (hK : IsMatrixEqPred26)
    (hO : IsMatrixExistsPred46) (h_step_hyp_33476 : IsWittSubspaceExistsPred274)
    (h_step_hyp_20032 : IsWittSubspaceExistsPred88) : IsMvpolyPolyMatrixExistsPred86 :=
  core_arithmetic_prop_lem_3202 (core_arithmetic_prop_lem_950 hD hT hG matrix_eq_zero_lem_168 hK hO)
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).2
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).1

theorem core_arithmetic_prop_lem_3994 (hD : IsMvpolyPolyMatrixExistsPred96) (hT : IsMatrixCardExistsPred6)
    (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8) (hK : IsMatrixEqPred26)
    (hO : IsMatrixExistsPred46) (h_step_hyp_33476 : IsWittSubspaceExistsPred274)
    (h_step_hyp_20032 : IsWittSubspaceExistsPred88) (hS : IsPolynomialRingsEqPred884) : IsPrimeSpectrumExistsPred6 :=
  core_arithmetic_prop_lem_1836 (core_arithmetic_prop_lem_950 hD hT hG matrix_eq_zero_lem_168 hK hO)
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).2
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).1
    (hS coeff_eq_lem_482)

theorem core_arithmetic_prop_lem_3588 (hD : IsMvpolyPolyMatrixExistsPred96) (hT : IsMatrixCardExistsPred6)
    (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8) (hK : IsMatrixEqPred26)
    (hO : IsMatrixExistsPred46) (h_step_hyp_33476 : IsWittSubspaceExistsPred274)
    (h_step_hyp_20032 : IsWittSubspaceExistsPred88) (hS : IsPolynomialRingsEqPred884) : IsPrimeSpectrumEqPred8 :=
  core_arithmetic_prop_lem_1348 (core_arithmetic_prop_lem_950 hD hT hG matrix_eq_zero_lem_168 hK hO)
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).2
    (core_arithmetic_prop_lem_3698 h_step_hyp_33476 h_step_hyp_20032 core_arithmetic_eq_lem_17630 core_arithmetic_lt_lem_462).1
    (hS coeff_eq_lem_482)

end Arithmetic2.AbelianHeights
