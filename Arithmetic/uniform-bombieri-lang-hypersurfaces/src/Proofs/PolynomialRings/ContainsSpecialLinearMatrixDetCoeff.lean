import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.CombinatoricsGraph.ArtinGaloisNs3042ConvexMeasureNs1104
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open MvPolynomial Module ArtinGaloisNs3042 ArtinGaloisNs2890
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def IsMatrixDetCoeffEqZeroPred (E : Subfield L) (z : ArtinGaloisStruct14 L N) : Prop :=
  ∀ (G : MatrixLinearNs70 L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def IsProdExistsPred (Φ : Fin (N + 1) → MatrixLinearNs70 L N) (a b : ℕ) (g : MatrixLinearNs70 L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end PolynomialRingsNs2312.ContainsSpecialLinear
