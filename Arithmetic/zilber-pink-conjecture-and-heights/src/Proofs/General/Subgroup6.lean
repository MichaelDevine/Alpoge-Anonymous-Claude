import Proofs.IntermediateField.IntermediateFieldMatrixFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def auxDef_6096 : Prop :=
  ∀ (c : AuxNs985 L J₀ Γ) s d, ∀ P ∈ aux_sym_94 L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ submoduleDef_128 L L P, c.AuxNs6552 s d J → ∃ γ ∈ Γ, aux_sym_47 γ J ∈ F

def auxDef_3745 : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, complexDef_231 L J₀ Γ δ V → {Q | Maximal (fun S => AuxNs5216 L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, auxDef_14139 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, AuxNs5216 L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, aux_sym_47 γ J ∈ F

def auxDef_12944 : Prop :=
  ∀ (m : ℕ) (L' : MatrixSumStruct m), ∀ P ∈ aux_sym_8060 L', ∀ V S, auxDef_14139 L J₀ Γ V → IsLeast {S | auxDef_9182 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, aux_sym_223 L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, auxDef_9182 L J₀ Γ T → (T ∩ submoduleDef_128 L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def auxDef_267 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ →
    auxDef_6096 L J₀ Γ ∧ auxDef_3745 L J₀ Γ ∧ auxDef_12944 L J₀ Γ

end aux_sym_6671
