import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank6

namespace AuxNs3857

open CategoryTheory NumberField IntermediateField Module

def finrankListDef (L : (aux_sym_335 × aux_sym_335) × ℕ → List (List aux_sym_335 × List (List (aux_sym_335 × List ℕ))))
    (b : ℕ) : Prop := numberFieldFinrankListDef_2 L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : AuxNs6036 ℚ⟮α⟯, AuxNs5676 x A → AuxNs5676 y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def computableDef_166 : Prop := ∀ [Primcodable aux_sym_335], computableDef_38 →
  (AuxNs2565.AuxNs417 → ∀ b, ∃ L, Computable L ∧ finrankListDef L b) ∧
    (AuxNs2565.computableDef_110 → ∃ L, Computable L ∧ ∀ b, finrankListDef L b)

end AuxNs3857
