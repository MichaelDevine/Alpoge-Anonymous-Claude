module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs2844

def IsArtinGaloisExistsPred372 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (A A' : IntermediateField ArtinGaloisStruct462 ℂ) (φ : A ≃ₐ[ArtinGaloisStruct462] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end ArtinGaloisNs2844
end Arithmetic2.AbelianHeights.Dual
