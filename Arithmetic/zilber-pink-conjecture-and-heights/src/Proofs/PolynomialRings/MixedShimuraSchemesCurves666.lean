import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura CoreArithmeticNs3622
def schemesCurvesDef_666 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def MvpolyPolyStruct118 : Prop := IsPolynomialRingsEqPred1054 fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (matrixLinearDef_510 D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ), schemesCurvesDef_666 s (F * u) = u.det ^ q * schemesCurvesDef_666 s F) ∧ ∀ μ F, IsFrame D μ₀ μ F → schemesCurvesDef_666 s (of F) ≠ 0 ∧
    ∀ (γ : matrixLinearDef_768 n) (β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), OptimalSubvarieties.MatrixLinearNs1276 β → PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x) →
      ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = matrix_linear_eq_lem_120 β δ (e.σ μ') ∧
        schemesCurvesDef_666 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (MatrixLinearNs2372.den β.1 (e.σ μ').1).det *
          B.D.detDef_26 (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = schemesCurvesDef_666 s (of F)
def ArtinGaloisStruct624 : Prop := IsPolynomialRingsEqPred1054 fun n D μ₀ g r B _ e => ∀ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
  (∀ F F', IsFrame D μ₀ μ₁ F → IsFrame D μ₀ μ₁ F' → ∃ u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) (MvPolynomial (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) ℂ),
    IsFrame D μ₀ μ₁ (L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ μ₁))) :) ∧ ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ μ))) = -L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ μ)))
def IsNormAbsSumExistsPred2 : Prop := IsPolynomialRingsEqPred1054 fun n D μ₀ g r B _ e => ∃ (l : MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℂ × IsPolynomialRingsEqPred490 B.D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (C : ℝ), ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
  μ = l (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1, mvpoly_poly_eq_lem_10 (e.σ μ).2) ∧ ∃ a t, IsMatrixLinearEqPred634 D μ₀ a ∧ t ∈ matrixLinearDef_1292 D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • mvpoly_poly_eq_lem_10 t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1 i j).im|) ∧ ∀ F, IsFrame D μ₀ μ₀ F → IsFrame D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsFrame D μ₀ μ ((1 + ad D.L ℂ (-(I • mvpoly_poly_eq_lem_10 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end MixedShimura
