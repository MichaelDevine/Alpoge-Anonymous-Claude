import Proofs.Matrix.MatrixMod35

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix aux_sym_6671 AuxNs6218
section
variable {n : ℕ} (D : aux_sym_2482 n) (μ₀ a : aux_sym_3583 n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def aux_sym_3127 : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def aux_sym_347 : Set (aux_sym_3583 n ℂ) := {μ ∈ aux_sym_94 D μ₀ | Sum.elim a μ ∈ aux_sym_2832.submoduleDef_84 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def aux_sym_305 {g r : ℕ} (𝔲 : aux_sym_2832.Sub r) (𝔥 : aux_sym_9078.Lie ((g + g) + (r + r))) : Prop := ∀ T T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 T T') →
  ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 Z Z')
def auxDef_2072 : Prop := auxDef_8165 fun _ r B => ∀ 𝔲 (E₂ : AuxStruct54) e₂ 𝔥 (G : aux_sym_5898 E₂.n) γ, ∀ δ ∈ B.D.aux_sym_5807 3, aux_sym_2902.auxDef_688 (E := E₂) e₂ → aux_sym_2832.AuxNs3229 γ → aux_sym_305 𝔲 𝔥 →
  ∃ h_step_36266 G', aux_sym_305 𝔲 h_step_36266 ∧ ∀ a, ∀ z ∈ B.X r, AuxNs21 B B e₂ 𝔥 G a z ↔ AuxNs21 B B e₂ h_step_36266 G' a (aux_sym_192 γ δ z)
def auxDef_404 : Prop := auxDef_9058 fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ aux_sym_94 D μ₀, ∀ (E₂ : AuxStruct54) e₂, aux_sym_2902.auxDef_688 (E := E₂) e₂ →
  (∀ G, aux_sym_3127 D G → (aux_sym_347 D μ₀ a G).Nonempty → ∃ 𝔥 G₂, aux_sym_305 𝔲 𝔥 ∧ {z | AuxNs21 B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' aux_sym_347 D μ₀ a G) ∧
  ∀ 𝔥 G₂, aux_sym_305 𝔲 𝔥 → ∀ μ ∈ aux_sym_94 D μ₀, AuxNs21 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, aux_sym_3127 D G ∧ aux_sym_347 D μ₀ a G = {μ' ∈ aux_sym_94 D μ₀ | AuxNs21 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def auxDef_11323 : Prop := auxDef_6380 → finrankDef_40 → iUnionDef_5 → auxDef_6233 → AuxNs3028 → auxDef_11238 → auxDef_8653 → auxDef_14198 → auxDef_8021 → auxDef_11117 → auxDef_2072 → auxDef_404 → auxDef_6593 → auxDef_366 → auxDef_4306 → auxDef_11638 →
  (∃ S, auxDef_1637 S) → finrankSubgroupComplexDef_2
end AuxNs1671
