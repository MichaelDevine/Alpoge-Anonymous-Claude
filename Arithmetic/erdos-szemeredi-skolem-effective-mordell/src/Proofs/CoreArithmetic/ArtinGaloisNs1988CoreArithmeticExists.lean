module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988
open Dual

def IsCoreArithmeticExistsPred162 : Prop := ∀ (s : ArtinGaloisDefsNs6) (L : Subfield ArtinGaloisStruct462) (π : ArtinGaloisStruct462) (C : Finset ArtinGaloisStruct462), CombinatoricsGraphNs372 s s.v L π →
  ∃ (L' : Subfield ArtinGaloisStruct462) (π' : ArtinGaloisStruct462), L ≤ L' ∧ (C : Set ArtinGaloisStruct462) ⊆ L' ∧ CombinatoricsGraphNs372 s s.v L' π'

def IsCoreArithmeticExistsPred490 : Prop := MatrixLinearRelationsNs → SchemesCurvesNs386 → ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → LinearRecurrenceNs4 ArtinGaloisStruct462 f →
    ∃ ψ ∈ K, sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ f

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988
