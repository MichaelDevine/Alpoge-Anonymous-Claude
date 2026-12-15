module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois1984
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart5

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_lem_1654 (hw : AnalyticZeroFree.Field.Quantitative.IsGaloisGaloisExistsPred L) (hq : IsArtinGaloisExistsPred488)
    (hD : Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L))) : IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L) :=
  artin_galois_prop_lem_1984 L hw hq
    (artin_galois_eq_lem_10036 L (artin_galois_eq_of_galois_lem_18 L) ArtinGaloisNs748.artin_galois_eq_lem_714 (convex_measure_eq_lem_5516 (AnalyticZeroFree.discr_prime_lt_lem L) hD))

end ArtinDedekindLSeries
