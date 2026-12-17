import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.Matrix.MatrixSubmoduleSubgroupDefs
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open aux_sym_9078.F (aux_sym_4243 AuxNs400)

abbrev aux_sym_5586 {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => aux_sym_9078.F.auxDef_14139 X 𝓕 Y ∧ Y ⊆ Z) W
def auxDef_13858 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ, AuxNs400 X θ 𝒯 →
  aux_sym_9078.F.Spec X θ aux_sym_1043 sp AuxStruct232 ζ → (∀ δ, ∃ c, ∀ V, AuxNs200 X θ δ V → AuxNs1384 θ c {p ∈ V | ¬ aux_sym_9078.F.AuxNs156 X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, AuxNs200 X θ δ V → ∀ W, aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W → ∃ Z, AuxNs200 X θ N Z ∧ aux_sym_5586 X (aux_sym_4243 θ) Z W
def aux_decl_756 : Prop := aux_sym_6649 → auxDef_13858
def subgroupComplexIInterDef : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (aux_sym_1043 h_step_11405 : Set A → Prop), AuxNs383.aux_sym_5238.aux_sym_280 a Λ X 𝓕 𝓕' → aux_sym_9078.F.AuxStruct322 X 𝓕 → (∀ S, aux_sym_1043 S → ∀ γ, aux_sym_1043 (a γ '' S)) →
  (∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_sym_9078.F.aux_decl_279 a ⊤ S) → aux_sym_9078.F.auxDef_10868 X 𝓕 aux_sym_1043 →
    (∀ V W, aux_sym_9078.F.aux_sym_223 X 𝓕' V → aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 V W → ∃ Y, aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V Y ∧ aux_sym_9078.F.aux_decl_279 a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, aux_sym_9078.F.aux_sym_223 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W → ∃ V' ∈ 𝒦, aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 (aux_sym_9078.F.aux_decl_279 a ⊤ V') (aux_sym_9078.F.aux_decl_279 a ⊤ W)) ∧
    (∀ Z W, aux_sym_9078.F.aux_sym_223 X 𝓕' Z → aux_sym_9078.F.auxDef_14139 X 𝓕 W → aux_sym_5586 X 𝓕' Z (aux_sym_9078.F.aux_decl_279 a ⊤ W) → aux_sym_5586 X 𝓕 Z W) ∧
    ∀ Z W, aux_sym_9078.F.aux_sym_223 X 𝓕 Z → aux_sym_5586 X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), aux_sym_5586 X 𝓕' (aux_sym_9078.F.aux_decl_279 a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (aux_sym_9078.F.aux_decl_279 a ⊤ W)
def auxDef_11573 : Prop := aux_sym_9078.F.aux_sym_10678 → subgroupComplexIInterDef
def complexIInterDef : Prop := ∀ (D : AuxStruct54) Γ (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, AuxNs326 D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, AuxNs200 D.X θ N Z →
    complexDef_231 D.L D.y₀ Γ C (aux_sym_1032 Γ (Z ∩ ⋂ q ∈ s, aux_sym_47 (γ q).1 '' Z))
def auxDef_12017 : Prop := aux_sym_6649 → auxDef_4049 → complexIInterDef

end aux_sym_6671.AuxNs165
