module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings1526
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart61
public import Proofs.ConvexMeasure.AbelianHeightsNormEq384
public import Proofs.ConvexMeasure.AbelianHeightsNormEq140
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart2
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart4
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart69
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois1090
public import Proofs.ConvexMeasure.AbelianHeightsDetAbsLe
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart6
public import Proofs.CoreArithmetic.AbelianHeightsCoeffEq354
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois58
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart13
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsIffPart2
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart22
public import Proofs.PolynomialRings.AbelianHeightsValuesMvpolyPolyEq
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart8
public import Proofs.ConvexMeasure.AbelianHeightsMatrix214
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart15
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNePart2
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart30
public import Proofs.CoreArithmetic.AbelianHeightsSumMem616
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart20
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart18
public import Proofs.PolynomialRings.AbelianHeightsNormLt52
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart11
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart10
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart27
public import Proofs.PolynomialRings.AbelianHeightsSchemesCurvesIffPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart52
public import Proofs.ConvexMeasure.AbelianHeightsRealizeMvpolyPolyEq
public import Proofs.MatrixLinear.AbelianHeightsRealisationMatrixLinearAbs
public import Proofs.ArtinGalois.AbelianHeightsRealizeMvpolyPolyEq
public import Proofs.ConvexMeasure.AbelianHeightsRealisationMatrixLinearAbs
public import Proofs.ConvexMeasure.AbelianHeightsMatrix132
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart3
public import Proofs.ConvexMeasure.AbelianHeightsConvexMeasureExists
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsExists
public import Proofs.ConvexMeasure.AbelianHeightsCoeffNormSum
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves246
public import Proofs.ConvexMeasure.AbelianHeightsMeasurableAbsEq
public import Proofs.TorusFourier.AbelianHeightsNormLeMatrixPart2
public import Proofs.MatrixLinear.AbelianHeightsSchemesCurvesIff
public import Proofs.CoreArithmetic.AbelianHeightsSumMem2018
public import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
public import Proofs.CoreArithmetic.AbelianHeightsFinrankCardEq
public import Proofs.ArtinGalois.AbelianHeightsBaseChangeArtinGalois1002
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdealPart2
public import Proofs.SchemesCurves.AbelianHeightsFinrankEq318
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart34
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart3
public import Proofs.CoreArithmetic.AbelianHeightsInjCoprime
public import Proofs.CoreArithmetic.AbelianHeightsSumEq180
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart74

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_21388 : IsMvpolyPolyMatrixNeZeroPred :=
  coeff_eq_lem_614 compact_eq_lem_4 measurable_eq_lem_84
    (polynomial_rings_eq_lem_760 det_eq_lem_198 core_arithmetic_eq_lem_5432)
    polynomial_rings_eq_lem_208 (coeff_eq_lem_582 abs_eq_zero_lem_54)

theorem core_arithmetic_exists_lem_246 : IsMvpolyPolyMatrixExistsPred88 :=
  convex_measure_eq_lem_2368 convex_measure_eq_lem_4018 artin_galois_eq_lem_4254

theorem core_arithmetic_prop_lem_2088
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) : IsMvpolyPolyMatrixExistsPred122 :=
  polynomial_rings_prop_lem_844 hNF h_step_hyp_23234 hIn h_step_hyp_9172 abs_eq_lem_166
    mvpoly_poly_eq_lem_2238 core_arithmetic_eq_lem_11892 polynomial_rings_lt_lem_116 core_arithmetic_eq_lem_18086
    core_arithmetic_eq_lem_6294 convex_measure_eq_lem_6860 compact_eq_lem_4
    polynomial_rings_eq_lem_7272 polynomial_rings_eq_lem_4280
    core_arithmetic_eq_zero_lem_1058 polynomial_rings_eq_lem_208
    (polynomial_rings_prop_lem_1526 compact_eq_lem_4 measurable_eq_lem_84
      det_eq_lem_198 core_arithmetic_eq_lem_5432 polynomial_rings_eq_lem_114
      convex_measure_eq_lem_7036)
    polynomial_rings_eq_lem_1282

theorem core_arithmetic_prop_lem_2474
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (hNB : IsMvpolyPolyMatrixExistsPred140)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) : IsMvpolyPolyMatrixExistsPred86 :=
  polynomial_rings_prop_lem_1798 (core_arithmetic_prop_lem_2088 hNF h_step_hyp_23234 hIn h_step_hyp_9172)
    (polynomial_rings_prop_lem_1254 hNB h_step_hyp_33476 core_arithmetic_eq_lem_7094)

theorem core_arithmetic_prop_lem_214
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) : IsMvpolyPolyMatrixExistsPred10 :=
  core_arithmetic_prop_lem_2078 h_step_hyp_23234 hIn h_step_hyp_9172
    (artin_galois_ne_zero_lem_870 abs_eq_lem_166 mvpoly_poly_eq_lem_2238)
    core_arithmetic_eq_lem_11892 polynomial_rings_lt_lem_116 core_arithmetic_eq_lem_18086 core_arithmetic_eq_lem_6294
    polynomial_rings_eq_lem_7272 polynomial_rings_eq_lem_4280

theorem core_arithmetic_prop_lem_2058
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) : IsMvpolyPolyMatrixExistsPred114 :=
  polynomial_rings_eq_lem_6310 (schemes_curves_eq_lem_3632 diff_eq_lem_64
    core_arithmetic_exists_lem_246) hNF hIn core_arithmetic_eq_lem_6294 core_arithmetic_eq_lem_24476

theorem core_arithmetic_prop_lem_2802
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (hNB : IsMvpolyPolyMatrixExistsPred140)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (h_mem_hyp_3848 : IsPrimeSpectrumIdealNormIdealNeZeroPred) : IsMvpolyPolyMatrixExistsPred102 :=
  polynomial_rings_eq_lem_6792 (core_arithmetic_prop_lem_2058 hNF hIn) hNB h_step_hyp_33476 h_mem_hyp_3848
    (polynomial_rings_eq_lem_3768 (core_arithmetic_prop_lem_214 h_step_hyp_23234 hIn h_step_hyp_9172) diff_eq_lem_64
      mvpoly_poly_exists_lem_62 core_arithmetic_exists_lem_246 mvpoly_poly_eq_lem_2238
      core_arithmetic_eq_lem_21388)
    coeff_eq_lem_354 schemes_curves_eq_lem_3110 coeff_norm_sum_eq_lem_2

theorem core_arithmetic_prop_lem_3840
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (hNB : IsMvpolyPolyMatrixExistsPred140)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (h_mem_hyp_3848 : IsPrimeSpectrumIdealNormIdealNeZeroPred) (h_step_hyp_57816 : IsPrimeSpectrumFinrankMatrixExistsPred2)
    (h_mem_hyp_3206 : IsMatrixLtPred50) (prop_fld_2140 : IsMatrixLtPred12) :
    IsPrimeSpectrumExistsPred6 :=
  core_arithmetic_prop_lem_3400 h_step_hyp_57816 h_mem_hyp_3206 prop_fld_2140 (core_arithmetic_prop_lem_2474 hNF h_step_hyp_23234 hIn h_step_hyp_9172 hNB h_step_hyp_33476)
    (core_arithmetic_prop_lem_2802 hNF h_step_hyp_23234 hIn h_step_hyp_9172 hNB h_step_hyp_33476 h_mem_hyp_3848) (core_arithmetic_prop_lem_2058 hNF hIn)
    (polynomial_rings_eq_lem_1422 (core_arithmetic_prop_lem_214 h_step_hyp_23234 hIn h_step_hyp_9172)
      diff_eq_lem_64 mvpoly_poly_exists_lem_62 core_arithmetic_exists_lem_246
      mvpoly_poly_eq_lem_2238 core_arithmetic_eq_lem_21388)
    (polynomial_rings_eq_lem_3346 polynomial_rings_eq_lem_5558
      (core_arithmetic_eq_lem_23460 artin_galois_eq_lem_452 artin_galois_eq_lem_4174)
      polynomial_rings_eq_lem_4588 schemes_curves_eq_lem_2972 schemes_curves_eq_lem_3824)
    artin_galois_eq_lem_3648
    (finrank_coeff_eq_lem coeff_eq_lem_376
      prime_spectrum_eq_lem_8 core_arithmetic_eq_lem_19936)
    schemes_curves_eq_lem_956

theorem core_arithmetic_prop_lem_230
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (hNB : IsMvpolyPolyMatrixExistsPred140)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (h_mem_hyp_3848 : IsPrimeSpectrumIdealNormIdealNeZeroPred) (h_step_hyp_57816 : IsPrimeSpectrumFinrankMatrixExistsPred2)
    (h_mem_hyp_3206 : IsMatrixLtPred50) (prop_fld_2140 : IsMatrixLtPred12) :
    IsPrimeSpectrumEqPred8 :=
  core_arithmetic_prop_lem_3762 h_step_hyp_57816 h_mem_hyp_3206 prop_fld_2140 (core_arithmetic_prop_lem_2802 hNF h_step_hyp_23234 hIn h_step_hyp_9172 hNB h_step_hyp_33476 h_mem_hyp_3848)
    polynomial_rings_eq_lem_5558
    (finrank_coeff_eq_lem coeff_eq_lem_376
      prime_spectrum_eq_lem_8 core_arithmetic_eq_lem_19936)
    schemes_curves_eq_lem_956

end Arithmetic2.AbelianHeights
