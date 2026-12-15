import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Filter Topology PureShimura.CombinatoricsGraphNs1064.P
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred idealIdealDef matrixMatrixDef_4)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {u u' g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ δ : matrixLinearDef_768 D.n}

theorem analytic_exists_lem_6 (c : ComplexAnalyticNs30 D) (h : D.ComplexAnalyticNs154 u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v core_arithmetic_eq_lem_15176 =>
  CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_4870 h ((c.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun w m => (c.bij.1 w m).1)
    ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin v).congr ((c.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun w m => (ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c m).symm))
theorem schemes_curves_eq_zero_of_diff_on_diff_lem (c : ComplexAnalyticNs30 D) (h : D.ComplexAnalyticNs154 u) (h' : D.ComplexAnalyticNs154 u') (hg : D.ComplexAnalyticNs154 g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (analytic_exists_lem_6 c h).eqOn_of_preconnected_of_eventuallyEq (analytic_exists_lem_6 c h') c.op.2.1.isPreconnected m
    ((((analytic_exists_lem_6 c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : IsDiffAbsExistsPred)
include cn
theorem complex_analytic_eq_lem_1024 (c : ComplexAnalyticNs30 D) (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : D.ComplexAnalyticNs154 u) : D.ComplexAnalyticNs154 (idealIdealDef D γ k u) :=
  core_arithmetic_eq_lem_2016 (f := fun y => u (arithmeticAction γ y)) ((polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c).1 h).comp (c.artin_galois_prop_lem_1672 γ a).differentiableOn fun v m =>
    (c.bij.2 _ (polynomial_rings_mem_lem_578 a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (polynomial_rings_mem_lem_578 a (c.bij.1 v m).1)).2.1.symm))
      (det_norm_ne_zero_lem cn _).1 (fun _ hy => (schemesCurvesDef_654 cn a hy).1) k
theorem matrix_linear_eq_lem_588 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) : idealIdealDef D δ k u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * idealIdealDef D (δ * γ) k u y := by
  rw [idealIdealDef, idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn a hy).1)]
theorem combinatorics_graph_exists_lem_2 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (b : IsMatrixLinearEqPred634 D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * u y) (hy : y ∈ D.X) :
    idealIdealDef D (γ * δ) k u y = idealIdealDef D δ k u y := by
  rw [idealIdealDef, idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn b hy).2.1, mul_pow, l _ (polynomial_rings_mem_lem_578 b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (schemesCurvesDef_654 cn a (polynomial_rings_mem_lem_578 b hy)).1)]
theorem norm_iff_lem_64 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) : idealIdealDef D γ k u y = u y ↔ u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * u y := by
  rw [idealIdealDef, div_eq_iff (pow_ne_zero _ (schemesCurvesDef_654 cn a hy).1), mul_comm]
theorem norm_exists_lem_42 : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ mvpoly_poly_coeff_le_lem_62).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, core_arithmetic_le_lem_5742, -, core_arithmetic_le_lem_5916, -⟩ := h y hy
  have MatrixLinearNs2180 : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := core_arithmetic_le_lem_5916.trans (mul_le_of_le_one_right MatrixLinearNs2180 core_arithmetic_le_lem_5742)
  rw [← (schemesCurvesDef_654 cn a hy).2.2] at core_arithmetic_le_lem_5916
  have core_arithmetic_le_lem_306 := core_arithmetic_le_lem_5916.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (polynomial_rings_mem_lem_578 a hy)).2.1) MatrixLinearNs2180)
  refine (one_le_sq_iff₀ (by positivity)).1 (core_arithmetic_le_lem_306.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
