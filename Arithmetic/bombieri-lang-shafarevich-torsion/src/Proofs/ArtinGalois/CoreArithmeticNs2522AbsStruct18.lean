import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField

def AbsStruct18 (b : ℕ) (δ : AlgebraicNumbers) {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) : Prop :=
  dim A ≤ b ∧ ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), ‖E.e δ‖ = 1 → ArtinGaloisNs3078 A w

def IsFinrankExistsPred130 (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List ArtinGaloisStruct642) (b : ℕ) : Prop :=
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b (2 * δ) A ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b (2 * δ) A → ∃ x ∈ R ((α, δ), b), CoreArithmeticNs3336 x A

def IsComputableExistsPred152 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ R, Computable R ∧ IsFinrankExistsPred130 R b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ R, Computable R ∧ ∀ b, IsFinrankExistsPred130 R b)

end CoreArithmeticNs2522
