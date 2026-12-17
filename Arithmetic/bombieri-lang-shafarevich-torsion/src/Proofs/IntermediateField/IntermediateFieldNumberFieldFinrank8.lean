import Proofs.Scheme.SchemeIntermediateFieldNumberField6

namespace AuxNs3857

open NumberField IntermediateField Module

def AuxNs6036.aux_decl_507 {K : aux_decl_563} (A : AuxNs6036 K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.aux_decl_432 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.AuxNs6688 w

def numberFieldFinrankListDef (L : (aux_sym_335 × aux_sym_335) × ℕ → List (List aux_sym_335 × List (List (aux_sym_335 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AuxNs6036 ℚ⟮α⟯, A.aux_decl_507 b (2 * δ) ∧ AuxNs5676 x A) ∧
      ∀ A : AuxNs6036 ℚ⟮α⟯, A.aux_decl_507 b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), AuxNs5676 x A

def computableDef_128 : Prop := ∀ [Primcodable aux_sym_335], computableDef_38 →
  (AuxNs2565.AuxNs417 → ∀ b, ∃ L, Computable L ∧ numberFieldFinrankListDef L b) ∧
    (AuxNs2565.computableDef_110 → ∃ L, Computable L ∧ ∀ b, numberFieldFinrankListDef L b)

end AuxNs3857
