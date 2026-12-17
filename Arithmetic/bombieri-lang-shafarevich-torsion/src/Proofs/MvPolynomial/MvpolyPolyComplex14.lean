module
public import Proofs.MvPolynomial.MvpolyPolyMatrix77

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private def mvpolyPolyComplexDef_14 {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ) :
    Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) D

private theorem eval_eq_of_mvpoly_complex_lem_26 {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ)
    (z : ℂ) : (mvpolyPolyComplexDef_14 D x v).eval z = eval (x + z • v) D := by
  unfold mvpolyPolyComplexDef_14
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem complex_eval_ne_zero_of_mvpoly_lem {d : ℕ} (D : MvPolynomial (Fin d) ℂ) {x y : Fin d → ℂ}
    (hx : eval x D ≠ 0) (hy : eval y D ≠ 0) :
    JoinedIn {s : Fin d → ℂ | eval s D ≠ 0} x y := by
  have hp : mvpolyPolyComplexDef_14 D x (y - x) ≠ 0 := by
    intro h
    apply hx
    have := eval_eq_of_mvpoly_complex_lem_26 D x (y - x) 0
    rw [h] at this
    simpa using this.symm
  have h_step_40890 : {z : ℂ | (mvpolyPolyComplexDef_14 D x (y - x)).IsRoot z}.Countable :=
    (Polynomial.finite_setOfPred_isRoot hp).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn := h_step_40890.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {z : ℂ | (mvpolyPolyComplexDef_14 D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, eval_eq_of_mvpoly_complex_lem_26, hx]
  have h1 : (1 : ℂ) ∈ {z : ℂ | (mvpolyPolyComplexDef_14 D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, eval_eq_of_mvpoly_complex_lem_26, hy]
  have hj := (hconn.joinedIn 0 h0 1 h1).map
    (f := fun z : ℂ => x + z • (y - x)) (by fun_prop)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj
  refine hj.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [Polynomial.IsRoot, eval_eq_of_mvpoly_complex_lem_26] using hz

public theorem aux_lem_4678 : mvpolyComplexEvalDef_36 := by
  intro d D hD
  have aux_sym_8036 : {s : Fin d → ℂ | eval s D ≠ 0}.Nonempty := by
    by_contra h
    apply hD
    apply MvPolynomial.funext
    intro s
    by_contra hs
    exact h ⟨s, by simpa using hs⟩
  refine (isPathConnected_iff.2 ⟨aux_sym_8036, fun x hx y hy => ?_⟩).isConnected
  exact complex_eval_ne_zero_of_mvpoly_lem D hx hy

end aux_sym_5167.aux_sym_6953
