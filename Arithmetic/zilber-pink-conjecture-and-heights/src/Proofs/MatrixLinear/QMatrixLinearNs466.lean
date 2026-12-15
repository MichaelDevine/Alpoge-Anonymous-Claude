import Proofs.MatrixLinear.MixedShimuraBoundsAbelianHeightsNs252

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MvPolynomial

def MatrixLinearNs466 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def WittSubspaceNs1056 (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone_2 (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure ArtinGaloisNs80 (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.MatrixLinearNs718 D μ₀ → ℂ),
    (∀ i, AbelianHeightsNs252 R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone_2 θ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
  sep : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, cone_2 θ {μ} = cone_2 θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone_2 θ {μ}, eval x P = 0}
  eqn : ∃ ζ, WittSubspaceNs1056 R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, MatrixLinearNs466 R P) ∧ cone_2 θ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def IsMvpolyPolyAbsExistsPred52 (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, WittSubspaceNs1056 b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, MatrixLinearNs466 b P) ∧
    S = {μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone_2 θ {μ}, aeval (fun o => o.elim η x) P = 0}

def IsSubmoduleAbsExistsPred (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | AbelianHeightsNs252 ω x} →
    IsMvpolyPolyAbsExistsPred52 D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.IsAbsExistsPred6 D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ → ∀ V b, OptimalSubvarieties.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) V →
  IsMvpolyPolyAbsExistsPred52 D μ₀ θ b V → {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, OptimalWithin D μ₀ Γ V W → IsMvpolyPolyAbsExistsPred52 D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop := ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D → ConvexMeasurePermNs D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), WittSubspaceNs16 D μ₀ Λ (ackermannBound s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ ArtinGaloisNs80 D μ₀ Λ θ (ackermannBound s) ∧
      IsSubmoduleAbsExistsPred D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end MixedShimuraBounds.Q
