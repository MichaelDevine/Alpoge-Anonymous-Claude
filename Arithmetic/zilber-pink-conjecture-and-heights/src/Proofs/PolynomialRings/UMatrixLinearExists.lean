import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582

set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs3740.U
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
def IsMatrixLinearExistsPred270 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ D₀ n q p b c₁, IsPolynomialRingsNeZeroPred D₀ → ContainsSpecialLinear D₀ → 0 < b → 0 < p → MatrixLinearNs2340 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι B B → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → d ≤ B →
    CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def IsPolynomialRingsLtPred152 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q →
  CoreArithmeticNs1748 D 1 τ p b 𝒥 → MatrixLinearNs2340 g M b → ConvexMeasureCellNs8 D Γ Y → CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → let z := fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)
  IsMvpolyPolyDerivExistsPred12 D.X z (W.deriv_eq_zero_lem D) ∧ ∀ k f, CoreArithmeticStepNs2 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end PureShimura.CoreArithmeticNs3740.U
