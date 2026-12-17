import Proofs.Matrix.MatrixDetTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671

def auxDef_5437 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ →
    auxDef_3 L J₀ Γ ∧ ∀ V, auxDef_14139 L J₀ Γ V → {Q | Maximal (fun S => AuxNs5216 L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, AuxNs5216 L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => AuxNs5216 L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end aux_sym_6671
