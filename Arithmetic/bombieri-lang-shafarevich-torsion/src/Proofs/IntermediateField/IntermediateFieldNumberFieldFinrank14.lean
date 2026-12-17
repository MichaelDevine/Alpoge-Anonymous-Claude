import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank3

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField

def aux_decl_507 (b : ℕ) (δ : aux_sym_4014) {K : AuxStruct297} (A : AuxNs4256 K) : Prop :=
  dim A ≤ b ∧ ∀ (w : AuxNs5604 K) (E : AuxNs79 w), ‖E.e δ‖ = 1 → AuxNs6688 A w

def numberFieldFinrankListDef_3 (R : (aux_sym_4014 × aux_sym_4014) × ℕ → List listDef_93) (b : ℕ) : Prop :=
  ∀ (α δ : aux_sym_4014) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : AuxNs4256 ℚ⟮α⟯, aux_decl_507 b (2 * δ) A ∧ AuxNs5676 x A) ∧
      ∀ A : AuxNs4256 ℚ⟮α⟯, aux_decl_507 b (2 * δ) A → ∃ x ∈ R ((α, δ), b), AuxNs5676 x A

def computableDef_128 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  (AuxNs2565.AuxNs417 → ∀ b, ∃ R, Computable R ∧ numberFieldFinrankListDef_3 R b) ∧
    (AuxNs2565.computableDef_110 → ∃ R, Computable R ∧ ∀ b, numberFieldFinrankListDef_3 R b)

end AuxNs4304
