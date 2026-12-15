module
public import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisPred92

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open NumberField Neron

def IsArtinGaloisExistsPred170 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety K) (𝒩 : SchemesCurvesNs618 A (𝓞 K)), A.dim = g ∧ IsArtinGaloisPropPred92 𝒩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
