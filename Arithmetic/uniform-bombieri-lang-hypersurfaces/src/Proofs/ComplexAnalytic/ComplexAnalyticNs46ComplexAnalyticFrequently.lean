import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ComplexAnalyticNs46

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma complex_analytic_frequently_lem_8 {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ t in 𝓝[≠] z, t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  let f : ℝ → ℂ := fun s => (1 - s) • z + s • w
  have hf : Continuous f := by fun_prop
  have core_arithmetic_eq_zero_lem_46 : f 0 = z := by simp [f]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ closedBall (0 : ℂ) 1 ∧ f s ≠ z := by
    intro s hs
    refine ⟨(convex_closedBall (0 : ℂ) 1) hz hw (by linarith [hs.2]) hs.1.le (by ring), fun h => ?_⟩
    have : s • (w - z) = 0 := by
      have : f s - z = s • (w - z) := by simp only [f]; module
      rw [← this, h, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hs.1.ne' h1
    · exact hwz (sub_eq_zero.1 h1)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => (hmem s hs).2⟩
    rw [← core_arithmetic_eq_zero_lem_46]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => (hmem s hs).1).frequently

private lemma cont_matrix_det_ne_zero_lem {k : ℕ} : Continuous fun B : Fin k → Space2 N => matrixMatrixDef_4 B := by
  unfold matrixMatrixDef_4
  refine continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Fin k → Space2 N => star (x a) ⬝ᵥ x b
  exact Continuous.dotProduct (by fun_prop) (by fun_prop)

theorem complex_analytic_eventually_of_analytic_lem (h_eq_hyp_4872 : CoreArithmeticStruct482) (C : Cone N n) {X : ℂ → Space2 N} {B : ℂ → Fin (n + 1) → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (B z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in 𝓝 z, C.IsFrame (X t) (B t) := by
  have h_mem_hyp_1406 : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → (∀ t ∈ closedBall (0 : ℂ) 1, f t = 0) → ∀ᶠ t in 𝓝 z, f t = 0 :=
    fun f hf h0 => hf.frequently_zero_iff_eventually_zero.1
      ((complex_analytic_frequently_lem_8 hz).mono fun t ht => h0 t ht)
  have h_step_hyp_38152 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 (hX z hz)
  have h_step_hyp_42998 : ∀ a l, AnalyticAt ℂ (fun t => B t a l) z := fun a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hB z hz) a)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_step_hyp_38152 p
  have heq : ∀ j, ∀ᶠ t in 𝓝 z, MvPolynomial.eval (X t) (C.eqn j) = 0 := fun j =>
    h_mem_hyp_1406 _ (matrix_linear_eq_of_mvpoly_poly_lem_444 _) fun t ht => (hF t ht).1.2 j
  have htan : ∀ a j, ∀ᶠ t in 𝓝 z, deriv_sum_eq_lem_42 (C.eqn j) (X t) ⬝ᵥ B t a = 0 := fun a j => by
    refine h_mem_hyp_1406 _ ?_ fun t ht => (hF t ht).2.1 a j
    simp only [dotProduct, deriv_sum_eq_lem_42]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.pderiv i (C.eqn j))).mul (h_step_hyp_42998 a i)
      using 1
    ext t
    simp [Finset.sum_apply]
  have coeff_ne_zero_of_val_lem : ∀ᶠ t in 𝓝 z, X t ≠ 0 := (hX z hz).continuousAt.eventually_ne (hF z hz).1.1
  have h_step_hyp_9926 : ∀ᶠ t in 𝓝 z, 0 < matrixMatrixDef_4 (B t) :=
    continuousAt_const.eventually_lt (cont_matrix_det_ne_zero_lem.continuousAt.comp (hB z hz).continuousAt)
      (((h_eq_hyp_4872 N (n + 1)).1 (B z)).2.1.2 (hF z hz).2.2)
  have heq' := Filter.eventually_all.2 heq
  have h_eq_hyp_8550 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (htan a)
  filter_upwards [heq', h_eq_hyp_8550, coeff_ne_zero_of_val_lem, h_step_hyp_9926] with t h1 h2 h3 h4
  exact ⟨⟨h3, h1⟩, h2, ((h_eq_hyp_4872 N (n + 1)).1 (B t)).2.1.1 h4⟩

end Arithmetic2.Hyperbolic.ComplexAnalyticNs46
