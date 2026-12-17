import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2

set_option autoImplicit false
namespace aux_sym_3620
open aux_sym_9078

def AuxNs6479 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_sym_4531 Γ) V → ∀ δ, complexDef_231 Set.univ M δ V →
    {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W}.Finite ∧ {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, auxDef_1201 (aux_sym_4531 Γ) Γ V W → mvpolyComplexDef_10 Set.univ M (dim (aux_sym_4531 Γ) W) (C δ) W

def auxDef_3690 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → AuxNs6479 g M fun δ => ack 8 (δ + M)

end aux_sym_3620
