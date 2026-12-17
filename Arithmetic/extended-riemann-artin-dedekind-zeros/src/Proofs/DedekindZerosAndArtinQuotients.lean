import Proofs.Galois.GaloisNumberFieldFinrankEq2
import Proofs.General.AuxLemmas1434
import Proofs.NumberField.NumberFieldMod50
import Proofs.Galois.GaloisIntermediateFieldNumberFieldExists2
import Proofs.General.AuxLemmas1414

namespace aux_sym_10207.DedekindZeroResults

open NumberField IsDedekindDomain

theorem aux_lem_1027 : numberFieldComplexDerivDef_5 :=
  aux_lem_18861 AuxNs288.aux_sym_340.aux_sym_8944 aux_sym_9833.aux_lem_19741

theorem artin_quotient_zero_conditions : ArtinQuotientZeroConditions :=
  aux_lem_12081 aux_lem_8672 AuxNs288.aux_sym_340.aux_lem_31251 AuxNs288.aux_sym_340.aux_sym_8944 AuxNs288.aux_sym_340.aux_lem_10602
    aux_sym_9833.aux_lem_19741

theorem exists_artin_euler_polynomial (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsArtinEulerPolynomial ρ v P :=
  fun v => AuxNs135.complex_exists_of_galois_lem ρ v

end aux_sym_10207.DedekindZeroResults
