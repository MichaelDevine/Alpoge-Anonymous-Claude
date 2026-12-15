import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankExistsPred182
import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4 NumberField IntermediateField

def IsFinrankNeZeroPred18 (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List ArtinGaloisStruct642) (b : ℕ) : Prop := IsFinrankExistsPred182 R b ∧
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : SchemesCurvesNs602 ℚ⟮α⟯, CoreArithmeticNs3336 x A → CoreArithmeticNs3336 y B → ¬ Isomorphic A B

def IsComputableExistsPred196 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ R, Computable R ∧ IsFinrankNeZeroPred18 R b) ∧
    (WittSubspaceNs424.IsComputableExistsPred134 → ∃ R, Computable R ∧ ∀ b, IsFinrankNeZeroPred18 R b)

variable (β : ℕ → ℕ)

def IsMatrixComputableExistsPred2 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, IsDiscrFinrankMatrixLePred (β n) n fun {K A e g} F =>
  ∀ (B : SchemesCurvesNs602 K) (F' : SchemesCurvesNs684 B e g) χ E E', MatrixLinearNs316 χ → MatrixLinearNs780 F.complex E k.factorial →
    MatrixLinearNs780 F'.complex E' k.factorial → (∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) →
    (∀ s, MatrixLinearNs1224 (F'.law s) (χ s) E' E') → Isomorphic A B → ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧
      CombinatoricsGraphNs14 F.complex F'.complex a ∧ (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def IsDiscrFinrankComputableIffPred [Primcodable AlgebraicNumbers] : Prop := ∃ T : (AlgebraicNumbers × ℕ) × ArtinGaloisStruct642 × ArtinGaloisStruct642 → Bool, Computable T ∧
  ∀ (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : SchemesCurvesNs602 ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → IsArtinGaloisLePred30 (β n) n A → IsArtinGaloisLePred30 (β n) n B → CoreArithmeticNs3336 x A → CoreArithmeticNs3336 y B →
      (T ((α, n), x, y) = true ↔ Isomorphic A B)

end CoreArithmeticNs2522
