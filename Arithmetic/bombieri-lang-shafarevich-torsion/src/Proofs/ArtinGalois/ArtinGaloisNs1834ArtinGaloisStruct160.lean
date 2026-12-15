module
public import Proofs.PolynomialRings.PolynomialRingsNs2126PolynomialRings1170

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1834
open Dual
open scoped NNReal

def ArtinGaloisStruct160 : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def ArtinGaloisStruct588 : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra ArtinGaloisStruct462 Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → ArtinGaloisNs2500 (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → PolynomialRingsNs2126.polynomialRingsDef_1170 w (l x) ∈ Subfield.closure (PolynomialRingsNs2126.polynomialRingsDef_1170 w '' (l '' S))

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1834
