import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEq
import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticEqPart4
import Proofs.CoreArithmetic.TensorLiouvilleTellNsCoreArithmetic470
import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrimePart2
import Proofs.CoreArithmetic.QuantitativeDegEq32

namespace ArtinDedekindLSeries.ArtinGaloisNs1970

open NumberField IsDedekindDomain

theorem zeta_lseries_eq_lem_2 : Statement2 :=
  artin_galois_eq_lem_5886 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 AnalyticZeroFree.all_number_fields_zero_free_above_half

theorem prime_spectrum_rep_galois_exists_lem : PrimeSpectrumRepGaloisStruct2 :=
  artin_galois_prop_lem_1204 core_arithmetic_eq_lem_6758 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24156 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_20824 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_8202
    AnalyticZeroFree.all_number_fields_zero_free_above_half

theorem artin_galois_prop_of_prime_spectrum_rep_lem_2 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsPrimeSpectrumRepPropPred ρ v P :=
  fun v => CoreArithmeticNs70.artin_galois_prop_of_prime_spectrum_rep_lem ρ v

end ArtinDedekindLSeries.ArtinGaloisNs1970
