import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace17

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def aux_sym_10230 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ idealAlgHomDef K M m v.asIdeal ⊤}

def idealDef_66 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = v.asIdeal}

end aux_sym_28

end AuxNs3766

end AuxNs288
