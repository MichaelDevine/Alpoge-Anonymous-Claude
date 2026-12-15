import Proofs.PolynomialRings.MatrixLinearNs116SchemesCurvesNs708

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

section Length
variable {ι : Type} [Fintype ι]

theorem polynomial_rings_le_lem_1180 (v : ι → ℂ) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_le_lem_202 (v : ι → ℂ) : 1 ≤ 1 + matrixNormSumDef v := le_add_of_nonneg_right (polynomial_rings_le_lem_1180 v)

theorem cont_lt_lem_10 (v : ι → ℂ) : 0 < 1 + matrixNormSumDef v := one_pos.trans_le (norm_le_lem_202 v)

theorem cont_eq_lem_56 : Continuous (matrixNormSumDef : (ι → ℂ) → ℝ) := by
  unfold Hyperbolic.matrixNormSumDef
  fun_prop

theorem lin_indep_iff_lem_6 (v : ι → ℂ) : matrixNormSumDef v = 0 ↔ v = 0 := by
  unfold Hyperbolic.matrixNormSumDef
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem norm_le_lem_1092 (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_le_lem_1186 (v : ι → ℂ) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  rw [← Real.le_sqrt (norm_nonneg _) (polynomial_rings_le_lem_1180 v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (polynomial_rings_le_lem_1180 v)).2 (norm_le_lem_1092 v i)

theorem norm_sum_le_lem_158 (v : ι → ℂ) : matrixNormSumDef v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [Hyperbolic.matrixNormSumDef] using Finset.sum_le_card_nsmul _ _ _ h

theorem norm_le_lem_182 (c : ℂ) (v : ι → ℂ) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp [Hyperbolic.matrixNormSumDef, mul_pow, Finset.mul_sum]

theorem polynomial_rings_le_lem_1558 (v w : ι → ℂ) : matrixNormSumDef (v + w) ≤ 2 * matrixNormSumDef v + 2 * matrixNormSumDef w := by
  simp only [Hyperbolic.matrixNormSumDef, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem polynomial_rings_le_of_norm_lem {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + matrixNormSumDef w ≤ (2 * Fintype.card ι + 2) * (1 + matrixNormSumDef v) := by
  have h1 := polynomial_rings_le_lem_1558 v (w - v)
  have h2 := norm_sum_le_lem_158 (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [polynomial_rings_le_lem_1180 v, mul_nonneg h4 (polynomial_rings_le_lem_1180 v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem mvpoly_poly_eq_lem_712 (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Space2 n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem mvpoly_poly_abs_exists_lem_8 (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : Space2 n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (mvpoly_poly_eq_lem_712 Q).continuous continuous_const

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : Space2 n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem abs_exists_of_mvpoly_poly_lem_12 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : Space2 n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨h_poly_hyp_58, h₀⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : Space2 n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ h_poly_hyp_58))

private theorem mvpoly_poly_tot_deg_le_lem_238 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + matrixNormSumDef ξ) := Real.one_le_sqrt.2 (norm_le_lem_202 ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + matrixNormSumDef ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [norm_le_lem_1092 ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + matrixNormSumDef ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem exp_norm_le_of_mvpoly_poly_lem (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := mvpoly_poly_tot_deg_le_lem_238 Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (norm_le_lem_202 ξ))

theorem complex_analytic_exists_lem_70 {O : Set (Space2 n)} (hO : IsOpen O) :
    ∃ (c : ℕ → Space2 n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : Space2 n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : Space2 n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, h_step_hyp_63212⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, h_step_hyp_63212⟩

theorem log_le_lem_1576 {X : Type} (U : MatrixLinearNs626 X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (norm_le_lem_202 _)

theorem exp_eq_lem_40 {X : Type} (U : MatrixLinearNs626 X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + matrixNormSumDef (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, MatrixLinearNs626.α, Real.exp_log (cont_lt_lem_10 _)]

end Arithmetic2.MilnorWood.MatrixLinearNs116
