import Proofs.ArtinGalois.PureShimuraBoundsCombinatoricsGraphNs30

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure MvpolyPolyStruct254 (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm L J₀ Γ (k * j) f → ∀ x ∈ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀)
  sep : ∀ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, cone_2 L J₀ θ {J} = cone_2 L J₀ θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, MatrixLinearNs466 R P) ∧ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed2 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ IsMvpolyPolyCoeffExistsPred22 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → IsMvpolyPolyCoeffExistsPred22 L J₀ θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def IsArtinGaloisExistsPred226 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ Γ, WittSubspaceNs16 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ,
  MvpolyPolyStruct254 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    IsArtinGaloisEqPred172 L J₀ θ M fun ω => ackermannBound (ω + ackermannBound s)

end PureShimuraBounds
