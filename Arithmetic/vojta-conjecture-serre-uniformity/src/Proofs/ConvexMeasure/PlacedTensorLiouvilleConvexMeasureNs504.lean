module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {s s' : ℝ → L} {x y : FilteredRingGrading L}

structure ConvexMeasureNs504 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem ConvexMeasureNs78.convex_measure_eq_lem_2594 {R : ℝ} (h : ConvexMeasureNs78 x R) : ConvexMeasureNs504 x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem convex_measure_eq_lem_3180 (h : (range x.step).Finite) : ConvexMeasureNs504 x.step :=
  let ⟨_, hR⟩ := convex_measure_eq_lem_3892 h
  hR.convex_measure_eq_lem_2594

theorem ConvexMeasureNs504.convex_measure_exists_lem_244 (h : ConvexMeasureNs504 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem ConvexMeasureNs504.core_arithmetic_prop_lem_12 (h : ConvexMeasureNs504 s) (c : ℝ) : ConvexMeasureNs504 fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem ConvexMeasureNs504.convex_measure_prop_lem_8 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') : ConvexMeasureNs504 fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.convex_measure_exists_lem_244
  obtain ⟨R', -, coeff_exists_of_mvpoly_poly_lem_32, -⟩ := h'.convex_measure_exists_lem_244
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), coeff_exists_of_mvpoly_poly_lem_32 _ (min_le_right _ _), inf_idem]

theorem ConvexMeasureNs504.abs_eq_lem_14 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') : ConvexMeasureNs504 fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.convex_measure_exists_lem_244
  obtain ⟨R', -, -, h_step_hyp_45996⟩ := h'.convex_measure_exists_lem_244
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), h_step_hyp_45996 _ (le_max_right _ _), sup_idem]

def core_arithmetic_eq_of_matrix_lem_476 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then mass_2 L else 0

theorem ConvexMeasureNs504.integrable_eq_lem_70 (h : ConvexMeasureNs504 s) : Integrable (core_arithmetic_eq_of_matrix_lem_476 s) := by
  obtain ⟨R, hR, low, high⟩ := h.convex_measure_exists_lem_244
  have h₁ : Antitone fun a => val (s a) := fun a b e => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then mass_2 L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CoreArithmeticExtendNs4.fin_place_log_le_lem, le_rfl]
  have int : IntegrableOn (core_arithmetic_eq_of_matrix_lem_476 s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [core_arithmetic_eq_of_matrix_lem_476, low a (not_le.1 h).le, ite_eq_left (by linarith), mass_2, sub_self]
  · rw [core_arithmetic_eq_of_matrix_lem_476, high a (not_le.1 h).le, ite_eq_right (by linarith), CoreArithmeticExtendNs4.val_bot, sub_self]

theorem convex_measure_eq_lem_7430 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = core_arithmetic_eq_of_matrix_lem_476 s a - core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊓ s' a) a := by
  rw [rel, core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476]; ring

theorem integrable_eq_lem_242 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊔ s' a) a - core_arithmetic_eq_of_matrix_lem_476 s' a := by
  rw [convex_measure_eq_zero_lem_872, core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476]; ring

theorem ConvexMeasureNs504.integrable_integral_eq_lem_6 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [convex_measure_eq_lem_7430 s s']
  exact h.integrable_eq_lem_70.sub (h.convex_measure_prop_lem_8 h').integrable_eq_lem_70

theorem ConvexMeasureNs504.integral_eq_lem_68 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, core_arithmetic_eq_of_matrix_lem_476 s a) - ∫ a, core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊓ s' a) a := by
  simp only [convex_measure_eq_lem_7430 s s']
  exact integral_sub h.integrable_eq_lem_70 (h.convex_measure_prop_lem_8 h').integrable_eq_lem_70

theorem ConvexMeasureNs504.integral_eq_lem_126 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊔ s' a) a) - ∫ a, core_arithmetic_eq_of_matrix_lem_476 s' a := by
  simp only [integrable_eq_lem_242 s s']
  exact integral_sub (h.abs_eq_lem_14 h').integrable_eq_lem_70 h'.integrable_eq_lem_70

theorem integral_eq_zero_lem_2 : ConvexMeasureNs78 (0 : FilteredRingGrading L) 0 :=
  ⟨fun a ha => convex_measure_lt_lem_302 (by simpa using ha), fun _ ha => convex_measure_le_lem_886 ha⟩

theorem abs_integral_ne_zero_lem : ∫ a, core_arithmetic_eq_of_matrix_lem_476 (0 : FilteredRingGrading L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [core_arithmetic_eq_of_matrix_lem_476, convex_measure_ne_zero_lem_168, ite_eq_left h.le, ite_eq_left h, mass_2, sub_self, Pi.zero_apply]
  · rw [core_arithmetic_eq_of_matrix_lem_476, convex_measure_ne_zero_lem_168, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CoreArithmeticExtendNs4.val_bot, sub_self, Pi.zero_apply]

theorem ConvexMeasureNs504.integral_eq_lem_234 (h : ConvexMeasureNs504 x.step) : x.integrable_integral_eq_of_tendsto_lem = ∫ a, core_arithmetic_eq_of_matrix_lem_476 x.step a := by
  have h₀ : ConvexMeasureNs504 (0 : FilteredRingGrading L).step := integral_eq_zero_lem_2.convex_measure_eq_lem_2594
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (complex_analytic_eq_lem_698 x 0) := (integrable_eq_lem_210 x 0).sub (integrable_eq_lem_126 x 0)
  have pos := integral_eq_lem_412 x 0
  have neg := integral_eq_lem_412 0 x
  rw [measurable_tendsto_mono_eq_lem x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_eq_lem_68 h,
    abs_integral_ne_zero_lem] at neg
  rw [h.integral_eq_lem_68 h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂complex_analytic_eq_lem_698 x 0 = x.integrable_integral_eq_of_tendsto_lem := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_eq_lem_210 x 0) (integrable_eq_lem_126 x 0), ← integral_eq_lem_418, ← integrable_integral_eq_lem_28, convex_measure_eq_zero_lem_854, sub_zero]
  have convex_measure_eq_lem_2568 : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (complex_analytic_eq_lem_698 x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part convex_measure_eq_lem_2568, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : FilteredRingGrading L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem ConvexMeasureNs504.integrable_eq_lem_38 (hx : ConvexMeasureNs504 x.step) (hy : ConvexMeasureNs504 y.step) : IntegrableOn (coeffAbsSumDef x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.convex_measure_exists_lem_244
  obtain ⟨R', hR', coeff_exists_of_mvpoly_poly_lem_32, h_step_hyp_45996⟩ := hy.convex_measure_exists_lem_244
  have core_arithmetic_eq_lem_9530 : ConvexMeasureNs78 x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have wittSubspaceDef_1018 : ConvexMeasureNs78 y (R + R') := ⟨fun a ha => coeff_exists_of_mvpoly_poly_lem_32 a (by linarith), fun a ha => h_step_hyp_45996 a (by linarith)⟩
  have anti : Antitone (coeffAbsSumDef x y) := fun r r' e =>
    integral_mono (hx.integrable_integral_eq_lem_6 (hy.core_arithmetic_prop_lem_12 r')) (hx.integrable_integral_eq_lem_6 (hy.core_arithmetic_prop_lem_12 r)) fun a =>
      convex_measure_le_lem_3936 _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * mass_2 L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (convex_measure_le_lem_4006 x y r)]
  refine convex_measure_le_lem_2512 core_arithmetic_eq_lem_9530 wittSubspaceDef_1018 (fun a => ?_) hr
  rw [rel]
  linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_156 (x.step a), CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (x.step a ⊓ y.step a)]

theorem convex_measure_eventually_lem_144 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact convex_measure_le_lem_460 (x.anti h) e.ge
  · exact (convex_measure_le_lem_460 (x.anti h) e.le).symm

theorem abs_eq_lem_816 : Dense {y : FilteredRingGrading L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := convex_measure_exists_lem_16 x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem convex_measure_eq_lem_798 (hx : (range x.step).Finite) (c : ℝ) : (range (x.convex_measure_eq_lem_126 c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem convex_measure_lt_lem_4 : (range (0 : FilteredRingGrading L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [convex_measure_ne_zero_lem_168]; split_ifs <;> simp)

theorem abs_eq_lem_826 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact convex_measure_lt_lem_4
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (convex_measure_eq_lem_7182 ht x a).symm⟩)

theorem cont_eq_lem_338 (c : ℝ) : Isometry fun x : FilteredRingGrading L => x.convex_measure_eq_lem_126 c :=
  Isometry.of_dist_eq fun x y => convex_measure_eq_lem_4590 x y c

theorem cont_eq_lem_164 : Continuous (integrable_integral_eq_of_tendsto_lem : FilteredRingGrading L → ℝ) := by
  have e : (integrable_integral_eq_of_tendsto_lem : FilteredRingGrading L → ℝ) = fun x => tensorLiouvilleDef_126 (const 1) x := funext fun x => by rw [convex_measure_eq_lem_1096, one_mul]
  rw [e]
  exact cont_eq_lem_206.comp (Continuous.prodMk_right _)

theorem convex_measure_eq_zero_lem_720 : (0 : FilteredRingGrading L).matrix_linear_eq_lem_3254 = 0 := by rw [matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_854, neg_zero, convex_measure_eq_lem_2798]

theorem abs_eq_lem_792 (t : ℝ≥0) (x : FilteredRingGrading L) : (t • x).matrix_linear_eq_lem_3254 = t • x.matrix_linear_eq_lem_3254 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_zero_lem_720]
  · ext a
    rw [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_412, convex_measure_eq_lem_7182 ht, convex_measure_eq_lem_7182 ht, convex_measure_eq_zero_lem_412, integral_le_lem_12]
    congr 1
    field_simp

end FilteredRingGrading
end PlacedTensorLiouville
