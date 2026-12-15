import Proofs.ArtinGalois.ArtinGaloisNs1736AbsStruct18

namespace ArtinGaloisNs1736

open NumberField IntermediateField Module

def IsArtinGaloisPropPred104 (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety ℚ⟮α⟯, A.AbsStruct18 b δ ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.AbsStruct18 b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), CoreArithmeticNs3336 x A

def IsComputableExistsPred92 : Prop := (∃ _ : Primcodable Algebraic2, IsComputableEqPred28) ∧ ∀ [Primcodable Algebraic2],
  IsComputableEqPred28 → (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ L, Computable L ∧ IsArtinGaloisPropPred104 L b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ L, Computable L ∧ ∀ b, IsArtinGaloisPropPred104 L b)

end ArtinGaloisNs1736
