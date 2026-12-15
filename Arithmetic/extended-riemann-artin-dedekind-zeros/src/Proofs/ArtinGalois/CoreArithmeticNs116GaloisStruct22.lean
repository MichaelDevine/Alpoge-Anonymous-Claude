import Proofs.ArtinGalois.ClassicalArtinGaloisEq
import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois1654
import Proofs.ArtinGalois.QuantitativeArtinGaloisLt

namespace ArtinDedekindLSeries.CoreArithmeticNs116

theorem GaloisStruct22 (h : AnalyticZeroFree.Field.Quantitative.GaloisDegStruct) (hq : IsArtinGaloisExistsPred488) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L) :=
  fun L _ _ _ hD => artin_galois_prop_lem_1654 L (AnalyticZeroFree.Field.Quantitative.artin_galois_eq_of_galois_lem_36 h L) hq hD

theorem core_arithmetic_eq_lem_19552 (h : AnalyticZeroFree.Field.Quantitative.GaloisDegStruct) (hq : IsArtinGaloisExistsPred488) : RepGaloisStruct :=
  ArtinDedekindLSeries.Classical.artin_galois_prop_of_galois_lem_2 (AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_4694 h) (GaloisStruct22 h hq)

theorem core_arithmetic_eq_lem_16818 (h : AnalyticZeroFree.Field.Quantitative.GaloisDegStruct) (hq : IsArtinGaloisExistsPred488) : PrimeSpectrumRepGaloisStruct :=
  ArtinDedekindLSeries.Classical.artin_galois_prop_of_galois_lem_30 (AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_4694 h) (GaloisStruct22 h hq)

theorem core_arithmetic_eq_lem_14848 (h : AnalyticZeroFree.Field.Quantitative.GaloisDegStruct) (hq : IsArtinGaloisExistsPred488) : ArtinHolomorphyProp :=
  ArtinDedekindLSeries.Classical.artin_galois_prop_of_galois_lem_4 (AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_4694 h) (GaloisStruct22 h hq)

end ArtinDedekindLSeries.CoreArithmeticNs116
