import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.RCoreArithmeticNs226

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
def IsCoreArithmeticExistsPred430 : Prop := ArtinGaloisStruct382 fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (matrixLinearDef_768 B.E.n × B.D.MatrixLinearNs1498)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c x.1 → B.D.PolynomialRingsNs6 P c x.2 → ∃ p ∈ F, PolynomialRingsNs6 p.1 p.2 c' x
def IsCoreArithmeticExistsPred226 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred658 fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : matrixLinearDef_768 E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.PolynomialRingsNs6 P c y → D'.PolynomialRingsNs6 P' c y' → E.PolynomialRingsNs6 Q c' (MatrixLinearNs806.card_abs_prod_le_lem e y y')
def IsPolynomialRingsEqPred48 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : CoreArithmeticNs3622 g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 B.D.n ℝ → κ' → ℂ) 𝒯 h_step_hyp_59978, B.D.Base M θ 𝒯 → B.D.Base M' θ' h_step_hyp_59978 → ∀ W,
    MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W ↔ MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co L) θ')) W ∧ abelian_heights_le_lem_94 M W = W
def IsCoreArithmeticIffPred68 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ W, SchemesCurvesGaloisNs D μ₀ Γ → (MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W ↔
  MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D.IsWittSubspaceLePred2 μ₀ Γ) W ∧ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W)
def IsCoreArithmeticIffPred56 : Prop := ∀ (D : PolynomialRingsNs280) y, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∀ (n : ℕ) (x : Fin n → CoreArithmeticNs1920 D.n ℤ) V, D.CoreArithmeticNs236 V y → MatrixLinearNs1216.Stab (MatrixLinearNs1216.complexAnalyticDef_62 y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ matrixLinearDef_666 V ↔ ∀ z : CoreArithmeticNs1920 D.n ℝ, (∀ i, Commute (MatrixLinearNs1216.submoduleDef_244 (x i)) z) → MatrixLinearNs1216.complexAnalyticDef_62 a a z = 0) →
    (∀ i, MatrixLinearNs1216.submoduleDef_244 (γ.1 * x i * (γ⁻¹).1) ∈ MatrixLinearNs1216.submoduleDef_294 (Set.range x)) → V.map (submoduleDef_162 γ).mulVecLin = V) ∧
  ∀ v w, IsSumExistsPred54 D y v w → IsSumExistsPred54 D (arithmeticAction γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end MixedShimura
