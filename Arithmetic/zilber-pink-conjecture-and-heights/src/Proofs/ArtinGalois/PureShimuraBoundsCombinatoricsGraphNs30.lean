import Proofs.PolynomialRings.PureShimuraBoundsMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ)

structure CombinatoricsGraphNs30 (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → MatrixLinearNs718 L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, IsForm L J₀ Γ k (Θ i)
  sep : ∀ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, cone_2 L J₀ Θ {J} = cone_2 L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀,
    (σ ∘ ·) '' cone_2 L J₀ θ {J} = cone_2 L J₀ θ {J'} ∧ (σ ∘ ·) '' cone_2 L J₀ Θ {J} = cone_2 L J₀ Θ {J'}

def AbelianHeightsStruct78 (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, WittSubspaceNs16 L J₀ Γ s → ∀ V, Closed2 L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → MatrixLinearNs718 L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CombinatoricsGraphNs30 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) Θ K s → IsMvpolyPolyCoeffExistsPred22 L J₀ Θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def IsArtinGaloisEqPred172 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, SchemesCurvesGaloisNs L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ core_arithmetic_eq_of_matrix_lem_476 L J₀ M, ∃ J' ∈ S, J = arithmeticAction γ J'}
    (∀ ω : ℕ, IsSubmoduleAbsExistsPred56 L J₀ Γ ω S → IsMvpolyPolyAbsExistsPred52 L J₀ θ (c ω) Z) ∧
      ∀ V W, Optimal L J₀ Γ V W → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ W ⊆ S} S → Comp2 L J₀ Γ W (V ∩ Z)

def WittSubspaceNs138 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) ζ, ArtinGaloisNs80 L J₀ θ M s ζ →
  AbelianHeightsStruct78 L J₀ θ M s ζ (towerBound n (ackermannBound s)) (ackermannBound s) ∧ IsArtinGaloisEqPred172 L J₀ θ M fun ω => ackermannBound (ω + s)

def CoreArithmeticNs150 : Prop := CoreArithmeticNs186 fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) ζ, ArtinGaloisNs80 L J₀ θ M s ζ →
  ∀ Γ, SchemesCurvesGaloisNs L J₀ Γ → ∀ V, Closed2 L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → MatrixLinearNs718 L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CombinatoricsGraphNs30 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) Θ K s' ∧ IsMvpolyPolyCoeffExistsPred22 L J₀ Θ K δ V

end PureShimuraBounds
