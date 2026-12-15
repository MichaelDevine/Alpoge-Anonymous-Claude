module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart5
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois590
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1984 (hw : AnalyticZeroFree.Field.Quantitative.IsGaloisGaloisExistsPred L) (hq : IsArtinGaloisExistsPred488) (hl : IsLogExistsPred38 L) :
    IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L) :=
  artin_galois_prop_lem_590 L hw (artin_galois_eq_of_galois_lem_18 L) (artin_galois_eq_lem_1898 L hq (artin_galois_eq_of_galois_lem_18 L)) hl

end ArtinDedekindLSeries
