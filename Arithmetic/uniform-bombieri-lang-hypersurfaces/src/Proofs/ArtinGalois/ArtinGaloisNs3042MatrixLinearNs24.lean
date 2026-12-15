import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisNs1476
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

def MatrixLinearNs24 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (T : ArtinGaloisNs1476 S Ω) (c : ℕ),
  T.MatrixLinearNs2732 c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.CoreArithmeticNs82 u β → ∃ (n : ℕ) (g : T.ConvexMeasureNs736 u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.CoreArithmeticNs3170 u J e₀ θ v → v.ArtinGaloisNs3068 g (θ * n : ℕ)
