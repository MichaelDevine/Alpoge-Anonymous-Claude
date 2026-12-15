import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisGalois
import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticEqPart4
import Proofs.CoreArithmetic.TensorLiouvilleTellNsCoreArithmetic470

namespace ArtinDedekindLSeries.Classical

theorem artin_galois_eq_lem_4216 (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : Statement2 :=
  artin_galois_eq_lem_5886 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 h_step_hyp_3308

theorem galois_eq_lem_10 (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : PrimeSpectrumRepGaloisStruct2 :=
  artin_galois_prop_lem_1204 core_arithmetic_eq_lem_6758 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24156 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_8202 h_step_hyp_3308

theorem artin_galois_prop_of_galois_lem_2 (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    RepGaloisStruct :=
  artin_galois_prop_of_galois_lem_48 core_arithmetic_eq_lem_6758 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24156 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_8202 h_step_hyp_3308 hQ

theorem artin_galois_prop_of_galois_lem_30 (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    PrimeSpectrumRepGaloisStruct :=
  artin_galois_prop_of_galois_lem_24 core_arithmetic_eq_lem_6758 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24156 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_8202 h_step_hyp_3308 hQ

theorem artin_galois_prop_of_galois_lem_4 (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    ArtinHolomorphyProp :=
  artin_galois_prop_of_galois_lem_42 core_arithmetic_eq_lem_6758 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24156 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_8202 h_step_hyp_3308 hQ

end ArtinDedekindLSeries.Classical
