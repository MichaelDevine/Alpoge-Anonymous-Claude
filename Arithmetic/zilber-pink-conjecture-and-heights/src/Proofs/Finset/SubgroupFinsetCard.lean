import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def auxDef_1314 (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, AuxNs200 L J₀ Γ C Z ∧ AuxNs5 L J₀ Γ W Z

def finsetCardIUnionDef (C : ℕ → ℕ) : Prop := ∀ δ V, AuxNs200 L J₀ Γ δ V →
  auxDef_1314 L J₀ Γ (C δ) {Q | Maximal (fun S => AuxNs5216 L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, auxDef_14139 L J₀ Γ V → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, auxDef_1314 L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, AuxNs5216 L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, AuxNs5216 L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, aux_sym_47 γ J ∈ F)

def AuxNs4497 : Prop := ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ aux_sym_8060 L → aux_sym_270 L s → AuxNs73 L J₀ Γ s → finsetCardIUnionDef L J₀ Γ fun δ => ack 22 (δ + s + 1)

end aux_sym_4729
