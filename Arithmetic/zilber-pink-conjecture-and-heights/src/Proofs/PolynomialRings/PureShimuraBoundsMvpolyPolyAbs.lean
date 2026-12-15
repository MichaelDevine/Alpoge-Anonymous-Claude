import Proofs.ArtinGalois.PureShimuraBoundsAbs436

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ)

def IsMvpolyPolyAbsExistsPred52 (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, MatrixLinearNs466 b P) ∧
      S = {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone_2 L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def IsSubmoduleAbsExistsPred (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), core_arithmetic_eq_of_matrix_lem_476 L J₀ M ≤ Γ → Γ ≤ core_arithmetic_eq_of_matrix_lem_476 L J₀ 1 → ∀ S, (∀ ω : ℕ, IsSubmoduleAbsExistsPred56 L J₀ Γ ω S → IsMvpolyPolyAbsExistsPred52 L J₀ θ (c ω) S) ∧
    ∀ V W, Optimal L J₀ Γ V W → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ W ⊆ S} S → Comp2 L J₀ Γ W (V ∩ S)

def CoreArithmeticNs120 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ, ArtinGaloisNs80 L J₀ θ M (ackermannBound s) ζ ∧
  ConvexMeasureNs48 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ IsSubmoduleAbsExistsPred L J₀ θ M fun ω => ackermannBound (ω + s)

end PureShimuraBounds
