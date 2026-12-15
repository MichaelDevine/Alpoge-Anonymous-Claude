module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs68
open Dual IntermediateField Filter
open scoped NNReal

def ArtinGaloisStruct374 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Ω] (s : ArtinGaloisDefsNs6)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[ArtinGaloisStruct462] Ω) (g : ℕ) (t : Fin g → F), LinearRecurrenceNs4 ArtinGaloisStruct462 t →
  ArtinGaloisNs1820 s.v η t → mvpolyPolyDerivDef_50 w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬IsArtinGaloisEqPred516 a w₀ ![a' f]

def ArtinGaloisStruct110 : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra ArtinGaloisStruct462 Φ] [Algebra ArtinGaloisStruct462 Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[ArtinGaloisStruct462] Ψ) (S : Set Φ), (∀ n, mvpolyPolyDerivDef_50 W (l n) = w) →
  (∀ n, mvpolyPolyDerivDef_50 W (l' n) = w) → adjoin ArtinGaloisStruct462 S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs68
