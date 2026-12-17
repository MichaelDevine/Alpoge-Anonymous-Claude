module

public import Proofs.Measure.MeasureIntegralPrimeEq2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime]

private def aux_sym_9595 (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma continuous_lem_172 (hp : 1 < p) : Continuous (aux_sym_9595 p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma aux_lem_30286 : Function.Periodic (aux_sym_9595 p) 1 := fun t => by simp [aux_sym_9595]
private lemma norm_le_lem_317 (hp : 1 < p) : ∃ C, ∀ t, ‖aux_sym_9595 p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (aux_lem_30286.compact_of_continuous one_ne_zero (continuous_lem_172 hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def measureIntegralDef (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, aux_sym_9595 p (Real.logb p μ - u) ∂m
private lemma integral_of_measure_lem {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * measureIntegralDef p m (Real.logb p l) := by
  have aux_sym_989 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [measureIntegralDef, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add aux_sym_989, Real.rpow_logb aux_sym_989 hb1 (div_pos hl hμ0)]
  simp only [aux_sym_9595]; field_simp
private lemma integral_eq_of_measure_lem_2 {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, measureIntegralDef p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, aux_sym_9595 p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold measureIntegralDef
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => aux_sym_9595 p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      aux_lem_30286.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := norm_le_lem_317 hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((continuous_lem_172 hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma eq_of_measure_lem_3 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (h_step_42243 : m Set.univ = m' Set.univ) (hk : ∀ u, measureIntegralDef p m u ≤ measureIntegralDef p m' u) (u : ℝ) :
    measureIntegralDef p m u = measureIntegralDef p m' u := by
  obtain ⟨C, hC⟩ := norm_le_lem_317 hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (measureIntegralDef p n) := fun n _ =>
    continuous_of_dominated (fun u => ((continuous_lem_172 hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (continuous_lem_172 hp).comp (continuous_const.sub continuous_id))
  set F := fun u => measureIntegralDef p m' u - measureIntegralDef p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      integral_eq_of_measure_lem_2 hp, integral_eq_of_measure_lem_2 hp]
    simp [integral_const, Measure.real, h_step_42243]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem eq_of_measure_integral_lem_3 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have aux_sym_989 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have h_step_49839 : ∀ u, measureIntegralDef p m u ≤ measureIntegralDef p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos aux_sym_989 u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, integral_of_measure_lem hp h hpos, integral_of_measure_lem hp h' hpos,
      Real.logb_rpow aux_sym_989 (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine aux_sym_4249.aux_sym_1256.aux_eq_lem_1543 h h' fun l hl => ?_
  simp only [aux_sym_4249.aux_sym_1256.aux_sym_4209.measureIntegralDef_2, aux_sym_4249.aux_sym_1256.aux_sym_4209.const, aux_sym_4249.aux_sym_1256.aux_sym_4209.auxDef_10748,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [integral_of_measure_lem hp h (NNReal.coe_pos.2 hl), integral_of_measure_lem hp h' (NNReal.coe_pos.2 hl),
    eq_of_measure_lem_3 hp hm h_step_49839]

end aux_sym_4249.aux_sym_1256
