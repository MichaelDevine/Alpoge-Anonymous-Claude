import Proofs.Matrix.MatrixDetTrace28
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace AuxNs383
open Matrix Complex AuxNs383.AuxNs4960
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6119 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_9136 aux_sym_4076 complexDef_327 aux_sym_472 AuxNs5727 aux_sym_5787 aux_sym_7570 aux_sym_179 AuxNs1940)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_833 (δ : aux_sym_5458 g) : AuxNs196 g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure ComplexNormStruct (X : Set (aux_sym_3628 g)) (M b : ℕ) (u : aux_sym_3628 g → ℂ) : Prop where
  aux_sym_5811 : aux_sym_8435 X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, aux_sym_9136 M τ' = s • aux_sym_9136 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖aux_sym_9136 M τ‖ ^ b
structure AuxStruct23 (𝔥 : Lie g) {G : Type} [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) (j : G → aux_sym_3628 g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) : Prop where
  aux_sym_10990 : aux_sym_2482 𝔥 a j w
  aux_sym_5190 : AuxNs5727 g M 𝒯
  aux_sym_9307 : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, aux_sym_96 𝔥 a j w γ δ
  sep : ∀ δ ∈ aux_sym_472 g M, ∀ τ ∈ aux_sym_108 𝔥, aux_sym_47 δ.1 τ ∈ aux_sym_108 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ aux_sym_108 𝔥,
    a γ σ = aux_sym_47 δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def auxDef_8036 : Prop := ∀ g, (∀ (δ : aux_sym_5458 g) τ, aux_sym_4719 (aux_sym_833 δ) τ = aux_sym_47 δ.1 τ ∧ auxDef_13675 (aux_sym_833 δ) τ = den δ.1 τ) ∧
  (∀ δ : aux_sym_5458 g, aux_sym_833 δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : aux_sym_3628 g, aux_sym_4719 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, aux_sym_8435 (aux_sym_5808 g) (fun τ => (auxDef_13675 u τ).det) ∧ (∀ p q, aux_sym_8435 (aux_sym_5808 g) fun τ => aux_sym_4719 u τ p q) ∧
    ∀ τ ∈ aux_sym_5808 g, aux_sym_4719 u τ ∈ aux_sym_5808 g ∧ aux_sym_822 (aux_sym_4719 u τ) = u * aux_sym_822 τ * u⁻¹ ∧
      ‖(auxDef_13675 u τ).det‖ ^ 2 * ((aux_sym_4719 u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        aux_sym_4719 (v * u) τ = aux_sym_4719 v (aux_sym_4719 u τ) ∧ auxDef_13675 (v * u) τ = auxDef_13675 v (aux_sym_4719 u τ) * auxDef_13675 u τ
def AuxNs2791 : Prop := ∀ g (𝔥 : Lie g) τ₀, aux_sym_7570 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : aux_sym_5458 g, AuxNs1940 M₀ δ.1 1 →
  ∀ τ ∈ aux_sym_108 𝔥, aux_sym_47 δ.1 τ ∈ aux_sym_108 𝔥 → AuxStruct196 𝔥 (aux_sym_833 δ)
def AuxNs3335 : Prop := ∀ g (𝔥 : Lie g) τ₀, aux_sym_7570 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, AuxStruct196 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : aux_sym_5458 g, AuxNs1940 N δ.1 1 → AuxStruct196 𝔥 (aux_sym_833 δ) → ∃ δ' : aux_sym_5458 g, u * aux_sym_833 δ = aux_sym_833 δ' * u
def auxDef_10655 : Prop := auxDef_8036 → AuxNs3335 → detSubgroupFinsetDef
def aux_sym_2533 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∀ b u, ComplexNormStruct (aux_sym_179 𝔩 τ₀) M b u →
  aux_sym_223 (aux_sym_179 𝔩 τ₀) (complexDef_327 M) {τ ∈ aux_sym_179 𝔩 τ₀ | u τ = 0}
def AuxNs1785 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w G₀ M 𝒯, AuxStruct23 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ aux_sym_4531 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ ComplexNormStruct (aux_sym_108 𝔥) M b fun τ => aux_sym_4076 M T τ * f τ ^ e
def AuxNs1725 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w G₀ M 𝒯, AuxStruct23 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ aux_sym_472 g M, ∀ τ ∈ aux_sym_108 𝔥, a γ τ = aux_sym_47 δ.1 τ) ∧
    ∀ h ∈ complexDef_327 M, ∃ f ∈ aux_sym_4531 𝔥 a j w Λ, ∀ τ ∈ aux_sym_108 𝔥, f τ = 0 ↔ h τ = 0
def AuxNs6120 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w, aux_sym_2482 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ aux_sym_4531 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ aux_sym_4531 𝔥 a j w Λ, ∀ τ ∈ aux_sym_108 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ aux_sym_4531 𝔥 a j w Γ, ∀ τ ∈ aux_sym_108 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def aux_sym_5538 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w G₀ M 𝒯, AuxStruct23 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Γ) W ↔ aux_sym_223 (aux_sym_108 𝔥) (complexDef_327 M) W ∧ aux_decl_279 a Γ W = W
def auxDef_5578 : Prop := aux_sym_2533 → AuxNs1785 → AuxNs1725 → AuxNs6120 → aux_sym_5538
def AuxNs3028 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w, aux_sym_2482 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ h_step_22272 ≤ 𝔥, a γ '' aux_sym_108 𝔨 = aux_sym_108 h_step_22272
def AuxNs3175 : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop), aux_sym_9078.F.AuxStruct322 X 𝓕 →
  aux_sym_9078.F.auxDef_10868 X 𝓕 aux_sym_1043 → aux_sym_1043 S → D ⊆ S → (∀ Z Z', aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  aux_sym_9078.F.AuxStruct322 D 𝓕 ∧ (∀ W, auxDef_14139 X 𝓕 W → W ⊆ S → auxDef_14139 D 𝓕 (W ∩ D)) ∧ aux_decl_20 D 𝓕 D = aux_decl_20 X 𝓕 S ∧
    aux_sym_9078.F.auxDef_10868 D 𝓕 (fun Y => ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (auxDef_7149 X 𝓕 aux_sym_1043 → auxDef_7149 D 𝓕 fun Y => ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Y = T ∩ D)
def auxDef_9806 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w G₀ M 𝒯, AuxStruct23 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ aux_sym_4531 𝔥 a j w ⊤, ∀ τ₀ ∈ aux_sym_108 𝔥, f τ₀ ≠ 0 → ∃ k f', AuxNs2025 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ aux_sym_108 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ aux_sym_108 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def auxDef_6280 : Prop := AuxNs2791 → AuxNs1725 → AuxNs6120 → aux_sym_5538 → AuxNs3028 → AuxNs3175 → AuxNs305

example {A : Type} (X : Set A) 𝓕 aux_sym_1043 : auxDef_7149 X 𝓕 aux_sym_1043 = aux_sym_9078.F.auxDef_7149 X 𝓕 aux_sym_1043 ∧
  auxDef_13087 X 𝓕 aux_sym_1043 = aux_sym_9078.F.auxDef_13087 X 𝓕 aux_sym_1043 := ⟨rfl, rfl⟩

end AuxNs383
