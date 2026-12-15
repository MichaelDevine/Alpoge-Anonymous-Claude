import Proofs.ArtinGalois.PureShimuraBoundsMvpolyPolyStruct254

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed2 L J₀ Γ V → ∀ b, IsMvpolyPolyAbsExistsPred52 L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal L J₀ Γ V W → IsMvpolyPolyAbsExistsPred52 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone_2 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def IsPolynomialRingsExistsPred402 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ Γ, WittSubspaceNs16 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ,
  MvpolyPolyStruct254 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    IsArtinGaloisEqPred172 L J₀ θ M (fun ω => ackermannBound (ω + ackermannBound s)) ∧ OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
