import Proofs.PolynomialRings.HZmodLePred10

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex PureShimura.PolynomialRingsNs280

def MatrixLinearNs130 {D : PolynomialRingsNs280} (c : D.MatrixLinearNs1498) : Prop := ∃ π : Fin 5 → CoreArithmeticNs1920 D.n ℚ, (∀ j, π 4 *ᵥ submoduleDef_248 (c.N j) = submoduleDef_248 (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.MatrixLinearNs62 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def IsCoreArithmeticExistsPred310 : Prop := ∀ D : PolynomialRingsNs280, ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧ (∀ c ∈ 𝒞, MatrixLinearNs130 c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ c ∈ 𝒞, arithmeticAction γ y ∈ c.set
def IsExpNormExistsPred26 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.MatrixLinearNs1498, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ normSumProdDef D θ 𝒯 y ∧ normSumProdDef D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def IsCoreArithmeticEqPred1832 : Prop := IsCoreArithmeticExistsPred310 → IsExpNormExistsPred26 → IsIdealTotDegLtPred
def MatrixLinearNs2598 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (k : ℕ), (∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → C.SchemesCurvesNs244 σ x x' u → C.SchemesCurvesNs244 σ (matrix_linear_eq_lem_120 D α x) x'' u'' → CoreArithmeticNs2200 u u'' α β →
    ∀ i j, σ (C.θ 3 (matrix_linear_eq_lem_120 D α x) i / (D.detDef_26 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (matrix_linear_eq_lem_120 D β x') i / (D.detDef_26 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end PureShimura.H
