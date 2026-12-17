import Proofs.Measure.MeasureIntegralMvpoly13

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Length
variable {ι : Type} [Fintype ι]

theorem aux_sym_6697 (v : ι → ℂ) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => by positivity

theorem aux_le_lem_1620 (v : ι → ℂ) : 1 ≤ 1 + aux_sym_1914 v := le_add_of_nonneg_right (aux_sym_6697 v)

theorem lt_of_complex_lem_25 (v : ι → ℂ) : 0 < 1 + aux_sym_1914 v := one_pos.trans_le (aux_le_lem_1620 v)

theorem continuous_lem_26 : Continuous (aux_sym_1914 : (ι → ℂ) → ℝ) := by
  unfold AuxNs5459.aux_sym_1914
  fun_prop

theorem iff_of_complex_lem_47 (v : ι → ℂ) : aux_sym_1914 v = 0 ↔ v = 0 := by
  unfold AuxNs5459.aux_sym_1914
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem norm_le_of_complex_lem_167 (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_le_lem_319 (v : ι → ℂ) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  rw [← Real.le_sqrt (norm_nonneg _) (aux_sym_6697 v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (aux_sym_6697 v)).2 (norm_le_of_complex_lem_167 v i)

theorem norm_le_lem_320 (v : ι → ℂ) : aux_sym_1914 v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [AuxNs5459.aux_sym_1914] using Finset.sum_le_card_nsmul _ _ _ h

theorem aux_eq_lem_2454 (c : ℂ) (v : ι → ℂ) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp [AuxNs5459.aux_sym_1914, mul_pow, Finset.mul_sum]

theorem aux_le_lem_8518 (v w : ι → ℂ) : aux_sym_1914 (v + w) ≤ 2 * aux_sym_1914 v + 2 * aux_sym_1914 w := by
  simp only [AuxNs5459.aux_sym_1914, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem le_of_norm_lem_4 {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + aux_sym_1914 w ≤ (2 * Fintype.card ι + 2) * (1 + aux_sym_1914 v) := by
  have h1 := aux_le_lem_8518 v (w - v)
  have h2 := norm_le_lem_320 (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [aux_sym_6697 v, mul_nonneg h4 (aux_sym_6697 v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem complex_deriv_of_mvpoly_lem_6 (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : AuxStruct22 n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem mvpoly_eval_ne_zero_of_complex_lem_9 (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : AuxStruct22 n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (complex_deriv_of_mvpoly_lem_6 Q).continuous continuous_const

theorem eval_ne_zero_lem_2 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : AuxStruct22 n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem eval_ne_zero_of_mvpoly_complex_lem_6 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : AuxStruct22 n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨h_step_30717, h₀⟩ := eval_ne_zero_lem_2 hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : AuxStruct22 n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ h_step_30717))

private theorem mvpoly_norm_le_of_complex_lem_10 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + aux_sym_1914 ξ) := Real.one_le_sqrt.2 (aux_le_lem_1620 ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + aux_sym_1914 ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [norm_le_of_complex_lem_167 ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + aux_sym_1914 ξ) ^ d i := by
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

theorem norm_eval_le_of_complex_lem (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := mvpoly_norm_le_of_complex_lem_10 Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (aux_le_lem_1620 ξ))

theorem dist_i_union_eq_lem {O : Set (AuxStruct22 n)} (hO : IsOpen O) :
    ∃ (c : ℕ → AuxStruct22 n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : AuxStruct22 n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : AuxStruct22 n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, h_step_55988⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, h_step_55988⟩

theorem aux_le_lem_10145 {X : Type} (U : aux_sym_2191 X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (aux_le_lem_1620 _)

theorem exp_eq_lem_40 {X : Type} (U : aux_sym_2191 X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + aux_sym_1914 (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, aux_sym_2191.α, Real.exp_log (lt_of_complex_lem_25 _)]

end aux_sym_5167.aux_sym_7962.AuxNs362
