import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField

def IsFinrankExistsPred182 (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List ArtinGaloisStruct642) (b : ℕ) : Prop :=
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b δ A ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b δ A → ∃ x ∈ R ((α, δ), b), CoreArithmeticNs3336 x A

def IsComputableExistsPred92 : Prop := (∃ _ : Primcodable AlgebraicNumbers, IsComputableEqPred28) ∧ ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ R, Computable R ∧ IsFinrankExistsPred182 R b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ R, Computable R ∧ ∀ b, IsFinrankExistsPred182 R b)

end CoreArithmeticNs2522
