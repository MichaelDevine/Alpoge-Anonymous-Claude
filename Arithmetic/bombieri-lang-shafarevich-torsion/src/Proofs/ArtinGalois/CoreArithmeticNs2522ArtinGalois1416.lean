import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart16

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField Finset

def artinGaloisDef_1416 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := ArtinGaloisNs2628.IsFinrankNeZeroPred (coreArithmeticDef_1242 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def artinGaloisDef_182 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  artinGaloisDef_1416 (core_arithmetic_eq_lem_12580 e) fun g => sumDef_642 e C g (core_arithmetic_eq_lem_12580 e g)

def IsDiscrFinrankComputableExistsPred8 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  ∃ R : (ℕ × ℕ) × AlgebraicNumbers × ℕ → List ArtinGaloisStruct642, Computable R ∧ ∀ (b E : ℕ) (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, IsArtinGaloisLePred30 b n A ∧ CoreArithmeticNs3336 x A) ∧
      ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → artinGaloisDef_182 e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, IsArtinGaloisLePred30 b n A → ∃ x ∈ R ((b, E), α, n), CoreArithmeticNs3336 x A

end CoreArithmeticNs2522
