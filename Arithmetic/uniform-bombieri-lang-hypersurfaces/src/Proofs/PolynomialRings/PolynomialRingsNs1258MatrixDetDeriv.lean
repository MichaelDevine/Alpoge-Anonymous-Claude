import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.PolynomialRingsNs1258

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def matrixDetDerivDef (P : ι → MvPolynomial (Fin N) ℂ) (y : Space2 N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem mvpoly_poly_cont_eq_lem (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : Space2 N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem mvpoly_poly_cont_eq_lem_8 (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (matrixDetDerivDef P) :=
  continuous_pi fun m => continuous_pi fun i => mvpoly_poly_cont_eq_lem (pderiv i (P m))

theorem has_deriv_eq_of_mvpoly_poly_lem_4 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space2 N} {V : Space2 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (deriv_sum_eq_lem_42 p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : deriv_sum_eq_lem_42 (C a) (X t) ⬝ᵥ V = 0 := by
      unfold deriv_sum_eq_lem_42
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [deriv_sum_eq_lem_42, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [deriv_sum_eq_lem_42, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm, mul_assoc]

omit [Fintype ι] in
theorem has_deriv_eq_of_mvpoly_poly_lem_2 (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space2 N} {V : Space2 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (matrixDetDerivDef P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => has_deriv_eq_of_mvpoly_poly_lem_4 (P m) h

theorem polynomial_rings_eq_of_mvpoly_poly_lem_204 (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space2 N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => has_deriv_eq_of_mvpoly_poly_lem_2 (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.PolynomialRingsNs1258
