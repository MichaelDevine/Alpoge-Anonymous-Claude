module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IntermediateField
open scoped NNReal

namespace ArtinGaloisNs626

def ArtinGaloisStruct306 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E]
  [Algebra ArtinGaloisStruct462 Ω] (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  IsArtinGaloisPropPred150 a b → LinearRecurrenceNs4 ArtinGaloisStruct462 T → LinearRecurrenceNs4 ArtinGaloisStruct462 T' → LinearRecurrenceNs4 ArtinGaloisStruct462 (Fin.append (a ∘ T) (b ∘ T'))

def IsArtinGaloisEqPred622 : Prop := IsArtinGaloisPropPred62 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), ArtinGaloisStruct134 s (mvpolyPolyDerivDef_50 w b) T' → ArtinGaloisNs1820 s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    IsArtinGaloisEqPred516 b w (a ∘ T)

end ArtinGaloisNs626
end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
