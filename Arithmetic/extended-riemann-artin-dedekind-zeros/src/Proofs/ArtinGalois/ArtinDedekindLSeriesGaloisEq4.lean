module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart14
public import Proofs.ArtinGalois.QuantitativeArtinGaloisLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

theorem galois_eq_lem_4 : AnalyticZeroFree.IsExpGaloisExistsPred :=
  AnalyticZeroFree.artin_galois_eq_lem_7394 (AnalyticZeroFree.artin_galois_prop_of_galois_lem
    (AnalyticZeroFree.convex_measure_eq_lem_5080 (AnalyticZeroFree.convex_measure_eq_lem_3276 AnalyticZeroFree.convex_measure_le_lem_1454)))

theorem artin_galois_eq_of_galois_lem_18 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L :=
  AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_7394 (AnalyticZeroFree.Field.Quantitative.artin_galois_prop_of_galois_lem L
    (AnalyticZeroFree.Field.Quantitative.convex_measure_eq_lem_5080
      (AnalyticZeroFree.Field.Quantitative.convex_measure_eq_lem_3276 (AnalyticZeroFree.Field.Quantitative.convex_measure_le_lem_1454 L))))

end ArtinDedekindLSeries
