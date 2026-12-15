module
public import Proofs.AbelianHeights.LogCotangentMvpolyPolyEq
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836

@[expose] public section

namespace Corollaries.LogCotangent

def PolynomialRingsNs284 : Prop := MatrixLinearNs2620 → ∀ A B, IsMvpolyPolyLogHeightEqZeroPred A B →
  IsMvpolyPolyEqPred130 (fun g => 3 * A (abelianHeightsDef_646 g)) fun g d => B (abelianHeightsDef_646 g) d + A (abelianHeightsDef_646 g) * abelianHeightsDef_646 g * d

def PolynomialRingsNs262 : Prop := ∀ A B, IsMvpolyPolyEqPred130 A B →
  IsMvpolyPolyExistsPred30 (fun g => A (abelianHeightsDef_646 g) * abelianHeightsDef_646 g ^ 4)
    fun g d => B (abelianHeightsDef_646 g) d + A (abelianHeightsDef_646 g) * abelianHeightsDef_646 g ^ 5 * d

end Corollaries.LogCotangent
