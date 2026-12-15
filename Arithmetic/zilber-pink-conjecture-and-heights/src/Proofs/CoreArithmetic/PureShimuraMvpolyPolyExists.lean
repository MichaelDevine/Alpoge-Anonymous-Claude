import Proofs.ArtinGalois.PureShimuraMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def IsMvpolyPolyExistsPred130 : Prop :=
  ∀ (c : ConvexMeasureNs240 L J₀ Γ) s d, ∀ P ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ IsSubmoduleAbsExistsPred72 L L P, c.PolynomialRingsLemmasNs s d J → ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def IsNcardAbsExistsPred10 : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, IsMvpolyPolyAbsExistsPred30 L J₀ Γ δ V → {Q | Maximal (fun S => WittSubspaceNs904 L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, Subvariety L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, WittSubspaceNs904 L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def IsAbsExistsPred352 : Prop :=
  ∀ (m : ℕ) (L' : MatrixMatrixSumStruct m), ∀ P ∈ matrix_linear_nonempty_lem_12 L', ∀ V S, Subvariety L J₀ Γ V → IsLeast {S | IsMatrixLinearExistsPred398 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, Closed2 L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, IsMatrixLinearExistsPred398 L J₀ Γ T → (T ∩ IsSubmoduleAbsExistsPred72 L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def IsPolynomialRingsExistsPred12 : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ →
    IsMvpolyPolyExistsPred130 L J₀ Γ ∧ IsNcardAbsExistsPred10 L J₀ Γ ∧ IsAbsExistsPred352 L J₀ Γ

end PureShimura
