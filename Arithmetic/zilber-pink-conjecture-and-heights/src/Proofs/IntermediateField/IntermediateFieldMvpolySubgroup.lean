import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.Y
open aux_sym_9078 MvPolynomial
variable {g : ℕ} (Γ : Subgroup (aux_sym_5458 g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (aux_sym_3628 g))

def auxDef_5437 : Prop := ∃ 𝒬 : Finset (Set (aux_sym_3628 g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, AuxNs5216 Γ Q ∧ Q ⊆ V ∧ mvpolyComplexDef_10 K M (dim (aux_sym_4531 Γ) Q) ω Q ∧ submoduleDef_86 Γ ω' Q) ∧
    ∀ S, AuxNs5216 Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def auxDef_10363 : Prop := auxDef_14139 (aux_sym_4531 Γ) V → ∀ S, IsLeast {S | AuxNs5216 Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ AuxNs781 K k P ∧ (∃ τ ∈ V, eval (aux_sym_9136 M τ) P ≠ 0) ∧
    ∀ T, AuxNs5216 Γ T → T ⊆ S → dim (aux_sym_4531 Γ) V + dim (aux_sym_4531 Γ) T < dim (aux_sym_4531 Γ) S → ∀ τ ∈ V ∩ T, eval (aux_sym_9136 M τ) P = 0

def auxDef_7562 : Prop := auxDef_14139 (aux_sym_4531 Γ) V → dim (aux_sym_4531 Γ) V = 1 → ∀ S, IsLeast {S | AuxNs5216 Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (aux_sym_3628 g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, AuxNs5216 Γ T → T ⊆ S → dim (aux_sym_4531 Γ) T + 2 ≤ dim (aux_sym_4531 Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = aux_sym_47 γ.1 τ₀) ∧ AuxNs823 K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | AuxNs5216 Γ T₀ ∧ τ ∈ T₀} T₀ ∧ submoduleDef_86 Γ ω' T₀

def AuxNs5246 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_sym_4531 Γ) V →
    ∀ δ D e K, 0 < e → AuxNs317 D K → complexDef_231 K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      auxDef_5437 Γ K M ω ω' V ∧ auxDef_10363 Γ K M ω V ∧ auxDef_7562 Γ K M ω ω' V

def auxDef_122 : Prop := ∀ g, AuxNs1460 fun M => ∃ C κ, AuxNs5246 g M C κ
def AuxNs2938 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → AuxNs5246 g M (aux_sym_1797 g M) (aux_sym_10288 M)

def AuxNs92 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ aux_sym_5808 g, AuxNs823 ⊥ M d τ →
    ∃ S, IsLeast {S | AuxNs5216 Γ S ∧ τ ∈ S} S ∧ submoduleDef_86 Γ ((aux_sym_10288 M * d : ℝ) ^ aux_sym_10288 M) S

end aux_sym_3620.Y
