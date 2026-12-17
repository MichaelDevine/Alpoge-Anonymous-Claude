import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def aux_sym_2043 (hr : galoisNumberFieldPlaceDef) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ aux_decl_572 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (aux_sym_857 hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def idealDef_16 : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end AuxNs4586
end AuxNs288
