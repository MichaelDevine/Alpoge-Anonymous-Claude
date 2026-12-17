import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.X
open aux_sym_9078
variable {g : ℕ}

def subgroupComplexDef_4 (Γ : Subgroup (aux_sym_5458 g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (aux_sym_3628 g)) : Prop :=
  ∃ 𝒬 : Set (Set (aux_sym_3628 g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, auxDef_552 (aux_sym_4531 Γ) Γ S V Q ∧ mvpolyComplexDef_10 K M (dim (aux_sym_4531 Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | AuxNs5216 Γ T ∧ Q ⊆ T} T ∧ submoduleDef_86 Γ ω' T) ∧
    ∀ W, auxDef_552 (aux_sym_4531 Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def auxDef_7569 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) → ∀ S V, AuxNs5216 Γ S → aux_sym_223 (aux_sym_4531 Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → AuxNs317 D K → complexDef_231 K M δ V →
      subgroupComplexDef_4 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def auxDef_2826 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → auxDef_7569 g M (aux_sym_1797 g M) (aux_sym_10288 M)

end aux_sym_3620.X
