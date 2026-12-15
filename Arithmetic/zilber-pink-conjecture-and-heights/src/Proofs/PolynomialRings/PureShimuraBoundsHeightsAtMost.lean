import Proofs.PolynomialRings.PureShimuraBoundsMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ)

def HeightsAtMost (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), core_arithmetic_eq_of_matrix_lem_476 L J₀ M ≤ Γ → Γ ≤ core_arithmetic_eq_of_matrix_lem_476 L J₀ 1 → ∀ V, Closed2 L J₀ Γ V → ∀ b, IsMvpolyPolyAbsExistsPred52 L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal L J₀ Γ V W → IsMvpolyPolyAbsExistsPred52 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone_2 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def Heights : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ, ArtinGaloisNs80 L J₀ θ M (ackermannBound s) ζ ∧
  ConvexMeasureNs48 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ IsSubmoduleAbsExistsPred L J₀ θ M (fun ω => ackermannBound (ω + s)) ∧
    HeightsAtMost L J₀ θ M fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
