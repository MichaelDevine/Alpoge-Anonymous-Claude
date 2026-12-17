import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank8

namespace AuxNs3857

open NumberField IntermediateField Module

def numberFieldFinrankListDef_2 (L : (aux_sym_335 × aux_sym_335) × ℕ → List (List aux_sym_335 × List (List (aux_sym_335 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AuxNs6036 ℚ⟮α⟯, A.aux_decl_507 b δ ∧ AuxNs5676 x A) ∧
      ∀ A : AuxNs6036 ℚ⟮α⟯, A.aux_decl_507 b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), AuxNs5676 x A

def computableDef_76 : Prop := (∃ _ : Primcodable aux_sym_335, computableDef_38) ∧ ∀ [Primcodable aux_sym_335],
  computableDef_38 → (AuxNs2565.AuxNs417 → ∀ b, ∃ L, Computable L ∧ numberFieldFinrankListDef_2 L b) ∧
    (AuxNs2565.computableDef_110 → ∃ L, Computable L ∧ ∀ b, numberFieldFinrankListDef_2 L b)

end AuxNs3857
