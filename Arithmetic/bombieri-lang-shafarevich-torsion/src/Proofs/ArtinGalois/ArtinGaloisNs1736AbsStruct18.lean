import Proofs.SchemesCurves.ArtinGaloisNs1736Algebraic2

namespace ArtinGaloisNs1736

open NumberField IntermediateField Module

def AbelianVariety.AbsStruct18 {K : Ground} (A : AbelianVariety K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.primeSpectrumDef_2 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.ArtinGaloisNs3078 w

def IsArtinGaloisPropPred72 (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety ℚ⟮α⟯, A.AbsStruct18 b (2 * δ) ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.AbsStruct18 b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), CoreArithmeticNs3336 x A

def IsComputableExistsPred152 : Prop := ∀ [Primcodable Algebraic2], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ L, Computable L ∧ IsArtinGaloisPropPred72 L b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ L, Computable L ∧ ∀ b, IsArtinGaloisPropPred72 L b)

end ArtinGaloisNs1736
