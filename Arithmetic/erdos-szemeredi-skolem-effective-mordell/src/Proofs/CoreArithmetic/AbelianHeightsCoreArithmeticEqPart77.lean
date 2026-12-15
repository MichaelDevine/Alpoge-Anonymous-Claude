module
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois44
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPrime
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois2414
public import Proofs.ArtinGalois.AbelianHeightsProfiniteNormLe486
public import Proofs.AbelianHeights.PrimeSpectrumIdeal
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart75

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_15200 (h : IsGaloisIdealDiscrExistsPred) : IsPrimeSpectrumIdealDiscrExistsPred2 :=
  artin_galois_prop_lem_44 artin_galois_eq_lem_1900 artin_galois_eq_lem_2872
    artin_galois_eq_lem_3060 abelian_heights_ne_zero_lem_234 core_arithmetic_eq_lem_14738 h

theorem core_arithmetic_prop_lem_2102 (hT : IsLogHeightDiscrFinrankExistsPred26) (hA : IsPrimeSpectrumFinrankExistsPred)
    (h : IsGaloisIdealDiscrExistsPred) : IsPrimeSpectrumFinrankExistsPred2 :=
  artin_galois_prop_lem_264 hT hA (core_arithmetic_eq_lem_15200 h)

end Arithmetic2.AbelianHeights
