module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceExists
public import Proofs.CoreArithmetic.AbelianHeightsNormEqMatrix
public import Proofs.ConvexMeasure.AbelianHeightsRealizeMvpolyPolyEq
public import Proofs.MatrixLinear.AbelianHeightsRealisationMatrixLinearAbs
public import Proofs.ArtinGalois.AbelianHeightsTraceIff278
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart8
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart8
public import Proofs.ArtinGalois.AbelianHeightsLePrimeSpectrum
public import Proofs.ArtinGalois.AbelianHeightsEq428
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois2014
public import Proofs.ArtinGalois.AbelianHeightsIff270
public import Proofs.ArtinGalois.AbelianHeightsLt86
public import Proofs.MatrixLinear.AbelianHeightsIffPrimeSpectrum
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3686
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart5
public import Proofs.WittSubspace.AbelianHeightsInfPlaceProd
public import Proofs.AbelianHeights.ValuationIffPrimeSpectrum
public import Proofs.ConvexMeasure.AbelianHeightsRealisationMatrixLinearAbs
public import Proofs.ConvexMeasure.AbelianHeightsMatrix132
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart3
public import Proofs.ArtinGalois.AbelianHeightsCoreSeparableExistsIdeal
public import Proofs.ArtinGalois.AbelianHeightsDiffEqMvpoly
public import Proofs.ArtinGalois.AbelianHeightsCoreSumEqZero
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceMvpoly
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart7
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart65
public import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix
public import Proofs.WittSubspace.AbelianHeightsInfPlaceSum
public import Proofs.ConvexMeasure.AbelianHeightsConvexMeasureExists
public import Proofs.ArtinGalois.AbelianHeightsRealizeMvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_2332 (hIn : IsAbelianHeightsExistsPred248)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred8 g M hM)
    (hBC : IsFinrankExistsPred58) : IsMvpolyPolyFinrankExistsPred66 :=
  witt_subspace_prop_lem_104 hIn convex_measure_eq_lem_7588 diff_eq_lem_64
    convex_measure_eq_lem_4018 artin_galois_eq_lem_4254 convex_measure_eq_lem_2368 schemes_curves_eq_lem_3632
    artin_galois_eq_lem_6680 artin_galois_eq_lem_9372
    (witt_subspace_prop_lem_280 artin_galois_eq_lem_864 artin_galois_eq_lem_10044
      core_arithmetic_prop_lem_3686 artin_galois_eq_lem_10132
      matrix_linear_eq_lem_12656 artin_galois_eq_lem_788
      artin_galois_eq_lem_2316 prime_eq_lem_128
      coeff_mem_lem_126 artin_galois_eq_lem_828 artin_galois_eq_lem_9722
      schemes_curves_eq_lem_4040)
    val_iff_lem_360 schemes_curves_eq_lem_2848 witt_subspace_eq_lem_3310
    core_arithmetic_eq_lem_7962 convex_measure_eq_lem_6860 mvpoly_poly_exists_lem_62
    core_arithmetic_eq_lem_11930 witt_subspace_ne_zero_lem_202 artin_galois_eq_lem_6414 log_height_log_eq_lem_4 hAlg hBC

end Arithmetic2.AbelianHeights
