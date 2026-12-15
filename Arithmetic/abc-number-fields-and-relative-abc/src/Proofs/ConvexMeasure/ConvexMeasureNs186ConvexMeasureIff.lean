module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

variable {x x' : FilteredRingGrading L}

theorem convex_measure_iff_lem_306 : ConvexMeasureShiftNs x x' ↔ ∀ᵐ p ∂complex_analytic_eq_lem_698 x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : FilteredRingGrading L).schemes_curves_eq_lem_2, a ∈ Icc (-0 : ℝ) 0 :=
      convex_measure_mem_lem_190 (convex_measure_lt_lem_302 (by simp)) fun a ha => convex_measure_le_lem_886 ha
    rw [← h, convex_measure_eq_zero_lem_898] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine convex_measure_iff_lem_82.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [integral_eq_lem_364, convex_measure_eq_zero_lem_898, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem convex_measure_eq_lem_7440 (h : ConvexMeasureShiftNs x x') : complex_analytic_eq_lem_698 x x' = x.schemes_curves_eq_lem_2.map fun a => (a, -a) := by
  rw [← convex_measure_eq_lem_5260 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [convex_measure_iff_lem_306.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem convex_measure_eq_lem_7664 (h : ConvexMeasureShiftNs x x') : x'.schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map Neg.neg := by
  rw [← convex_measure_eq_lem_2862 x x', convex_measure_eq_lem_7440 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem convex_measure_eq_lem_1580 (h : ConvexMeasureShiftNs x x') : x'.integrable_integral_eq_of_tendsto_lem = -x.integrable_integral_eq_of_tendsto_lem := by
  rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_7664 h, integral_map (by fun_prop) (by fun_prop), integral_neg, integrable_integral_eq_of_tendsto_lem]

theorem convex_measure_le_lem_2230 (h : ConvexMeasureShiftNs x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.schemes_curves_eq_lem_2.real (Icc a b) := by
  rw [← tendsto_eq_lem_66, convex_measure_eq_lem_7440 h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem convex_measure_le_lem_4306 (h : ConvexMeasureShiftNs x x') (a : ℝ) : mass_2 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.schemes_curves_eq_lem_2.real (Iic a) := by
    rw [← convex_measure_eq_lem_1800, convex_measure_eq_lem_7664 h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.schemes_curves_eq_lem_2) (Iio_subset_Iic_self (a := a))
  rw [integrable_integral_lt_lem_4] at this
  linarith

theorem convex_measure_eq_lem_5050 (h : ConvexMeasureShiftNs x x') {a b : ℝ} (hab : x.schemes_curves_eq_lem_2 (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [convex_measure_le_lem_2230 h, Measure.real, hab, ENNReal.toReal_zero])

private theorem convex_measure_eq_zero_lem_1052 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30, h, CoreArithmeticExtendNs4.val_bot, add_zero]

theorem convex_measure_eq_lem_2380 (h : ConvexMeasureShiftNs x x') {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have norm_exists_of_closed_lem := convex_measure_eq_lem_5050 h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq norm_exists_of_closed_lem (CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (by rw [convex_measure_eq_zero_lem_1052 norm_exists_of_closed_lem]; exact convex_measure_le_lem_4306 h a))

theorem convex_measure_lt_lem_62 (h : ConvexMeasureShiftNs x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have norm_exists_of_closed_lem : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    convex_measure_eq_lem_5050 h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 dir]
    exact iSup_eq_bot.2 fun b => by simpa using norm_exists_of_closed_lem (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine convex_measure_le_of_tendsto_lem_30 (f := fun _ => mass_2 L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_lt_lem_12 x a).const_add _)
    have h₁ := convex_measure_eq_zero_lem_1052 (norm_exists_of_closed_lem c hc)
    have h₂ := convex_measure_le_lem_2072 (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [convex_measure_le_lem_4306 h c]

private theorem convex_measure_le_lem_2872 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂complex_analytic_eq_lem_698 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (complex_analytic_eq_lem_698 x x').real (Ici a ×ˢ Ici b) = 0 := by rw [tendsto_eq_lem_66, h.inf_eq_bot, CoreArithmeticExtendNs4.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (complex_analytic_eq_lem_698 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, convex_measure_eq_lem_1912, measurable_eq_lem_130,
      ← convex_measure_eq_zero_lem_1052 h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, measurable_eq_lem_174, mass_2, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem convex_measure_prop_lem_1336 {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : ConvexMeasureShiftNs x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine convex_measure_iff_lem_306.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => convex_measure_le_lem_2872 (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem convex_measure_prop_lem_830 (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hφ' : ConvexMeasureNs412 fun a => -φ (-a)) :
    ConvexMeasureShiftNs (comp φ hφ x) (comp _ hφ' x') := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [convex_measure_iff_lem_306, convex_measure_eq_lem_5052, ae_map_iff measurable_exp_eq_of_cont_lem_2.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [convex_measure_iff_lem_306.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem abs_eq_zero_lem_200 (x : FilteredRingGrading L) : ∀ᵐ a, x.schemes_curves_eq_lem_2 {a} = 0 := by
  have count : {a | 0 < x.schemes_curves_eq_lem_2 {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
