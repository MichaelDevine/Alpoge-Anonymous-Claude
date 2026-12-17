import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMvpolyNs20

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_343 (P : ι → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem continuous_eval_of_mvpoly_lem (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : AuxStruct22 N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem continuous_of_mvpoly_complex_lem_2 (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (aux_sym_343 P) :=
  continuous_pi fun m => continuous_pi fun i => continuous_eval_of_mvpoly_lem (pderiv i (P m))

theorem deriv_eval_of_mvpoly_lem_2 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → AuxStruct22 N} {V : AuxStruct22 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (aux_sym_5438 p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : aux_sym_5438 (C a) (X t) ⬝ᵥ V = 0 := by
      unfold aux_sym_5438
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [aux_sym_5438, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [aux_sym_5438, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem deriv_eval_of_mvpoly_lem (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → AuxStruct22 N} {V : AuxStruct22 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (aux_sym_343 P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => deriv_eval_of_mvpoly_lem_2 (P m) h

theorem complex_analytic_of_mvpoly_lem_4 (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → AuxStruct22 N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => deriv_eval_of_mvpoly_lem (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMvpolyNs20
