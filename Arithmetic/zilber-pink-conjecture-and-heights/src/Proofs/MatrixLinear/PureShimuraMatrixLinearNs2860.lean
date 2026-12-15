import Proofs.MatrixLinear.PureShimuraPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def MatrixLinearNs2860 {n : ℕ} (u : ℕ → CoreArithmeticNs1920 n ℤ) (g : CoreArithmeticNs1920 n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def PolynomialRingsNs280.LinearRecurrenceNs6.rho {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (s : Finset ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Set (CoreArithmeticNs1920 D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2860 ℓ u g}

def CoreArithmeticNs50 {n : ℕ} {K : Type} [Field K] (H : Set (CoreArithmeticNs1920 n K)) (W : Submodule K (IsPolynomialRingsEqPred490 n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def CoreArithmeticNs3080 : Prop := Nonempty WittSubspaceNs1120 ∧ ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2860 ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).rho ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : IsPolynomialRingsEqPred490 D.n ℚ | ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 b = 0})) ∧
    ∀ W, CoreArithmeticNs50 ((S.C D).rho ℓ s y) W → ∃ W', IsCompl W W' ∧ CoreArithmeticNs50 ((S.C D).rho ℓ s y) W'

end PureShimura
