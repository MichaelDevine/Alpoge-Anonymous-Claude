import Proofs.ArtinGalois.ArtinGaloisNs1736ArtinGaloisPred104

namespace ArtinGaloisNs1736

open CategoryTheory NumberField IntermediateField Module

def IsArtinGaloisPropPred108 (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop := IsArtinGaloisPropPred104 L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : AbelianVariety ℚ⟮α⟯, CoreArithmeticNs3336 x A → CoreArithmeticNs3336 y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def IsComputableExistsPred196 : Prop := ∀ [Primcodable Algebraic2], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ L, Computable L ∧ IsArtinGaloisPropPred108 L b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ L, Computable L ∧ ∀ b, IsArtinGaloisPropPred108 L b)

end ArtinGaloisNs1736
