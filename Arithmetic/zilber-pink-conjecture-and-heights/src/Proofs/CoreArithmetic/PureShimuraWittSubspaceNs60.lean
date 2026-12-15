import Proofs.ArtinGalois.PureShimuraMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura

def WittSubspaceNs60 : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ → 0 < M →
    (∀ γ, IsMatrixLinearEqPred634 L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : ConvexMeasureNs240 L J₀ Γ, ∀ S, WittSubspaceNs904 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialRingsLemmasNs ∅ d J

end PureShimura
