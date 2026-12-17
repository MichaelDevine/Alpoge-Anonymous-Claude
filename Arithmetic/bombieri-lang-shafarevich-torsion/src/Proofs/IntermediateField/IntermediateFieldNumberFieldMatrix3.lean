import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank11
import Proofs.NumberField.NumberFieldMatrixDet11

namespace AuxNs4304

open Matrix SchemeGaloisNs NumberField IntermediateField

def numberFieldFinrankListDef_5 (R : (aux_sym_4014 × aux_sym_4014) × ℕ → List listDef_93) (b : ℕ) : Prop := numberFieldFinrankListDef_4 R b ∧
  ∀ (α δ : aux_sym_4014) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : AuxNs4256 ℚ⟮α⟯, AuxNs5676 x A → AuxNs5676 y B → ¬ AuxNs6453 A B

def computableDef_166 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  (AuxNs2565.AuxNs417 → ∀ b, ∃ R, Computable R ∧ numberFieldFinrankListDef_5 R b) ∧
    (AuxNs2565.computableDef_110 → ∃ R, Computable R ∧ ∀ b, numberFieldFinrankListDef_5 R b)

variable (β : ℕ → ℕ)

def matrixComputableDef : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, numberFieldFinrankRingHomDef_20 (β n) n fun {K A e g} F =>
  ∀ (B : AuxNs4256 K) (F' : AuxNs4899 B e g) χ E E', AuxNs947 χ → AuxNs1974 F.complex E k.factorial →
    AuxNs1974 F'.complex E' k.factorial → (∀ s, AuxNs3118 (F.law s) (χ s) E E) →
    (∀ s, AuxNs3118 (F'.law s) (χ s) E' E') → AuxNs6453 A B → ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧
      AuxNs246 F.complex F'.complex a ∧ (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def numberFieldFinrankComputableDef_2 [Primcodable aux_sym_4014] : Prop := ∃ T : (aux_sym_4014 × ℕ) × listDef_93 × listDef_93 → Bool, Computable T ∧
  ∀ (α : aux_sym_4014) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : AuxNs4256 ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → auxDef_3244 (β n) n A → auxDef_3244 (β n) n B → AuxNs5676 x A → AuxNs5676 y B →
      (T ((α, n), x, y) = true ↔ AuxNs6453 A B)

end AuxNs4304
