module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs1040
open MeasureTheory
open scoped ENNReal

def ConvexMeasureStruct134 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)]
  (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) (R : ∀ j, Subalgebra ArtinGaloisStruct462 (E j)) (C : Type)
  [CommRing C] [Algebra ArtinGaloisStruct462 C], PolynomialRingsNs88 i → ∀ ρ : ∀ j, R j →ₐ[ArtinGaloisStruct462] C,
    ∃ ρ' : Algebra.adjoin ArtinGaloisStruct462 (⋃ j, i j '' (R j : Set (E j))) →ₐ[ArtinGaloisStruct462] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin ArtinGaloisStruct462 (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def ProdIntegralStruct : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end ArtinGaloisNs1040
end Arithmetic2.AbelianHeights.Dual
