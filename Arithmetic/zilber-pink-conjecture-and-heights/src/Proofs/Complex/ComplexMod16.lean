import Mathlib

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs4960

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop)

def aux_sym_223 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def auxDef_14139 (W : Set A) : Prop :=
  aux_sym_223 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def aux_decl_20 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, auxDef_14139 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (aux_decl_20 X 𝓕 W)
def aux_sym_3781 (W : Set A) : ℤ := (sInf {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def auxDef_1201 (V W : Set A) : Prop := auxDef_14139 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', auxDef_14139 X 𝓕 W' → W ⊂ W' → W' ⊆ V → aux_sym_3781 X 𝓕 aux_sym_1043 W < aux_sym_3781 X 𝓕 aux_sym_1043 W'
def auxDef_552 (S V W : Set A) : Prop :=
  ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def auxDef_7149 : Prop := ∀ V, auxDef_14139 X 𝓕 V → {W | auxDef_1201 X 𝓕 aux_sym_1043 V W}.Finite
def auxDef_13087 : Prop :=
  ∀ S V, aux_sym_1043 S → auxDef_14139 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, auxDef_552 X 𝓕 aux_sym_1043 S V Q) ∧ ∀ W, auxDef_552 X 𝓕 aux_sym_1043 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def aux_decl_443 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def AuxNs6434 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, auxDef_14139 X 𝓕 (aux_decl_443 R {p})) ∧ (∀ W, aux_sym_223 X 𝓕 W → aux_decl_443 R W = W) ∧
    (∀ S, aux_sym_1043 S → auxDef_14139 X 𝓕 S) ∧ IsGreatest (aux_decl_20 X 𝓕 X) N ∧
    ∀ W, auxDef_14139 X 𝓕 W → ∃ S, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S) ∧
  auxDef_7149 X 𝓕 aux_sym_1043 ∧ auxDef_13087 X 𝓕 aux_sym_1043
end

end AuxNs383.AuxNs4960
