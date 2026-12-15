import Proofs.ArtinGalois.PureShimuraBoundsAbs436

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def IsNcardExistsPred2 (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, CutOutInWeight L J₀ Γ C Z ∧ Comp2 L J₀ Γ W Z

def IsCardAbsExistsPred26 (C : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight L J₀ Γ δ V →
  IsNcardExistsPred2 L J₀ Γ (C δ) {Q | Maximal (fun S => WittSubspaceNs904 L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, Subvariety L J₀ Γ V → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, IsNcardExistsPred2 L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, WittSubspaceNs904 L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, WittSubspaceNs904 L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F)

def CoreArithmeticNs2632 : Prop := ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ matrix_linear_nonempty_lem_12 L → ConvexMeasurePermNs L s → WittSubspaceNs16 L J₀ Γ s → IsCardAbsExistsPred26 L J₀ Γ fun δ => ack 22 (δ + s + 1)

end PureShimuraBounds
