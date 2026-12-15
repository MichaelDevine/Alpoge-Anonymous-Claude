module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure150Part2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime]

private def mvpoly_poly_sum_eq_zero_lem_14 (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma cont_eq_lem_278 (hp : 1 < p) : Continuous (mvpoly_poly_sum_eq_zero_lem_14 p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma norm_exists_lem_230 : Function.Periodic (mvpoly_poly_sum_eq_zero_lem_14 p) 1 := fun t => by simp [mvpoly_poly_sum_eq_zero_lem_14]
private lemma norm_exists_lem_250 (hp : 1 < p) : ∃ C, ∀ t, ‖mvpoly_poly_sum_eq_zero_lem_14 p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (norm_exists_lem_230.compact_of_continuous one_ne_zero (cont_eq_lem_278 hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def IsLogIntegralEqZeroPred (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, mvpoly_poly_sum_eq_zero_lem_14 p (Real.logb p μ - u) ∂m
private lemma log_integral_eq_lem_4 {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * IsLogIntegralEqZeroPred p m (Real.logb p l) := by
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [IsLogIntegralEqZeroPred, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add polynomial_rings_eq_lem_496, Real.rpow_logb polynomial_rings_eq_lem_496 hb1 (div_pos hl hμ0)]
  simp only [mvpoly_poly_sum_eq_zero_lem_14]; field_simp
private lemma integral_eq_lem_430 {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, IsLogIntegralEqZeroPred p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, mvpoly_poly_sum_eq_zero_lem_14 p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold IsLogIntegralEqZeroPred
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => mvpoly_poly_sum_eq_zero_lem_14 p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      norm_exists_lem_230.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := norm_exists_lem_250 hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((cont_eq_lem_278 hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma convex_measure_eq_lem_1640 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (h_sum_hyp_258 : m Set.univ = m' Set.univ) (hk : ∀ u, IsLogIntegralEqZeroPred p m u ≤ IsLogIntegralEqZeroPred p m' u) (u : ℝ) :
    IsLogIntegralEqZeroPred p m u = IsLogIntegralEqZeroPred p m' u := by
  obtain ⟨C, hC⟩ := norm_exists_lem_250 hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (IsLogIntegralEqZeroPred p n) := fun n _ =>
    continuous_of_dominated (fun u => ((cont_eq_lem_278 hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (cont_eq_lem_278 hp).comp (continuous_const.sub continuous_id))
  set F := fun u => IsLogIntegralEqZeroPred p m' u - IsLogIntegralEqZeroPred p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      integral_eq_lem_430 hp, integral_eq_lem_430 hp]
    simp [integral_const, Measure.real, h_sum_hyp_258]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem convex_measure_eq_of_log_integral_lem {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have h_step_hyp_56312 : ∀ u, IsLogIntegralEqZeroPred p m u ≤ IsLogIntegralEqZeroPred p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos polynomial_rings_eq_lem_496 u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, log_integral_eq_lem_4 hp h hpos, log_integral_eq_lem_4 hp h' hpos,
      Real.logb_rpow polynomial_rings_eq_lem_496 (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_lem_150 h h' fun l hl => ?_
  simp only [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs884.integralDef_32, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs884.const, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs884.logPrimeDef_8,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [log_integral_eq_lem_4 hp h (NNReal.coe_pos.2 hl), log_integral_eq_lem_4 hp h' (NNReal.coe_pos.2 hl),
    convex_measure_eq_lem_1640 hp hm h_step_hyp_56312]

end PlacedTensorLiouville.MatrixLinearNs370
