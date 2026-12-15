import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum

set_option autoImplicit false
noncomputable section
namespace PureShimura

def IsCardExistsPred64 : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ →
    WellDefined L J₀ Γ ∧ ∀ V, Subvariety L J₀ Γ V → {Q | Maximal (fun S => WittSubspaceNs904 L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, WittSubspaceNs904 L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => WittSubspaceNs904 L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end PureShimura
