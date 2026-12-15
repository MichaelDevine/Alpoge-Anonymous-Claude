module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_5954 (x y : FilteredRingGrading L) (c : ℝ) :
    complex_analytic_eq_lem_698 (x.convex_measure_eq_lem_126 c) y = (complex_analytic_eq_lem_698 x y).map fun p => (p.1 + c, p.2) :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_zero_lem_412, ← tendsto_eq_lem_66]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem convex_measure_le_of_measurable_lem_50 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem convex_measure_le_lem_2860 (x y : FilteredRingGrading L) (a : ℝ) :
    complex_analytic_eq_lem_698 (propIndicator (x.step a)) y = (complex_analytic_eq_lem_698 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  convex_measure_eq_lem_4326 _ _ fun c b => by
    rw [map_measureReal_apply ((convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [convex_measure_le_lem_3596 _ h₀, top_inf_eq, ← measurable_eq_lem_130 x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [convex_measure_lt_lem_182 _ h₀ h₁, ← tendsto_eq_lem_66]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [convex_measure_eq_lem_5914 _ h₁, bot_inf_eq, CoreArithmeticExtendNs4.val_bot, ← measureReal_empty (μ := complex_analytic_eq_lem_698 x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem integral_eq_lem_418 (x y : FilteredRingGrading L) : x.integrable_integral_eq_of_tendsto_lem = ∫ p, p.1 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integrable_integral_eq_lem_28 (x y : FilteredRingGrading L) : y.integrable_integral_eq_of_tendsto_lem = ∫ p, p.2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_2862 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_eq_lem_210 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable one_le_two
theorem integrable_eq_lem_126 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_464 x y).integrable one_le_two
theorem integrable_eq_lem_28 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable_mul (convex_measure_eq_lem_464 x y)

theorem convex_measure_eq_lem_1172 (x y : FilteredRingGrading L) (c : ℝ) : tensorLiouvilleDef_126 (x.convex_measure_eq_lem_126 c) y = tensorLiouvilleDef_126 x y + c * y.integrable_integral_eq_of_tendsto_lem := by
  rw [integral_eq_lem_164, integral_eq_lem_164, convex_measure_eq_lem_5954, integral_map (by fun_prop) (by fun_prop), integrable_integral_eq_lem_28 x y, ← integral_const_mul,
    ← integral_add (integrable_eq_lem_28 x y) ((integrable_eq_lem_126 x y).const_mul c)]
  simp only [add_mul]

theorem convex_measure_eq_lem_5708 (x y : FilteredRingGrading L) (c : ℝ) : tensorLiouvilleDef_126 x (y.convex_measure_eq_lem_126 c) = tensorLiouvilleDef_126 x y + c * x.integrable_integral_eq_of_tendsto_lem := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1172, convex_measure_eq_lem_500]

theorem convex_measure_eq_lem_6068 (c : ℝ) : (0 : FilteredRingGrading L).convex_measure_eq_lem_126 c = const c := by
  ext a; simp [convex_measure_ne_zero_lem_168, convex_measure_le_lem_3048]

theorem convex_measure_eq_lem_1096 (c : ℝ) (y : FilteredRingGrading L) : tensorLiouvilleDef_126 (const c) y = c * y.integrable_integral_eq_of_tendsto_lem := by
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_lem_1172, convex_measure_eq_zero_lem_578, zero_add]

theorem convex_measure_eq_zero_lem_802 (x : FilteredRingGrading L) (c : ℝ) : (x.convex_measure_eq_lem_126 c).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem + c * mass_2 L := by
  rw [integral_eq_lem_418 _ x, convex_measure_eq_lem_5954, integral_map (by fun_prop) (by fun_prop), integral_eq_lem_418 x x,
    integral_add (integrable_eq_lem_210 x x) (integrable_const c), integral_const, measurable_eq_lem_174, smul_eq_mul, mul_comm]

theorem convex_measure_eq_zero_lem_854 : (0 : FilteredRingGrading L).integrable_integral_eq_of_tendsto_lem = 0 := by
  simpa [convex_measure_eq_zero_lem_128] using (convex_measure_eq_lem_1096 (L := L) 1 0).symm

theorem card_sum_eq_lem_40 (c : ℝ) : (const c : FilteredRingGrading L).integrable_integral_eq_of_tendsto_lem = c * mass_2 L := by
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_zero_lem_802, convex_measure_eq_zero_lem_854, zero_add]

theorem integral_le_lem_12 (t : ℝ≥0) (x : FilteredRingGrading L) : (t • x).integrable_integral_eq_of_tendsto_lem = t * x.integrable_integral_eq_of_tendsto_lem := by
  simpa [convex_measure_eq_lem_1096] using convex_measure_eq_lem_5064 t (const 1) x

theorem integral_le_lem_42 (x y : FilteredRingGrading L) (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lem_164, convex_measure_le_lem_2860, integral_map
    ((convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem convex_measure_eq_lem_3612 (S : L) : (propIndicator S).step 1 = S := convex_measure_lt_lem_182 S one_pos le_rfl

theorem convex_measure_eq_lem_240 (x y : FilteredRingGrading L) (a b : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) (propIndicator (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const)
  have law : complex_analytic_eq_lem_698 y (propIndicator (x.step a)) = (complex_analytic_eq_lem_698 x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [measurable_tendsto_mono_eq_lem, convex_measure_le_lem_2860, Measure.map_map measurable_swap
      ((convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [convex_measure_eq_lem_500, integral_le_lem_42, law, integral_map hm.aemeasurable
    (convex_measure_le_of_measurable_lem_50 b measurable_snd measurable_const).aestronglyMeasurable, ← tendsto_eq_lem_66,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem convex_measure_eq_lem_1918 (S T : L) : tensorLiouvilleDef_126 (propIndicator S) (propIndicator T) = val (S ⊓ T) := by
  simpa only [convex_measure_eq_lem_3612] using convex_measure_eq_lem_240 (propIndicator S) (propIndicator T) 1 1

theorem abs_eq_zero_lem_96 : propIndicator (⊤ : L) = const 1 := by
  ext a; simp only [convex_measure_le_lem_1502, convex_measure_le_lem_3048]; split_ifs with h h' <;> first | rfl | linarith

theorem convex_measure_eq_zero_lem_478 : propIndicator (⊥ : L) = 0 := by
  ext a; simp only [convex_measure_le_lem_1502, convex_measure_ne_zero_lem_168, ite_self]

theorem convex_measure_eq_lem_3758 (S : L) : (propIndicator S).integrable_integral_eq_of_tendsto_lem = val S := by
  simpa [abs_eq_zero_lem_96, convex_measure_eq_lem_1096] using convex_measure_eq_lem_1918 ⊤ S

theorem integral_eq_lem_300 (S : L) : norm_integral_eq_of_measurable_lem (propIndicator S) ^ 2 = val S := by rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1918, inf_idem]

theorem integral_eq_lem_364 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x ^ 2 = ∫ a, a ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  have diag : complex_analytic_eq_lem_698 x x = x.schemes_curves_eq_lem_2.map fun a => (a, a) := convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← convex_measure_eq_lem_1800]
    congr 1
    ext p
    simp
  rw [← convex_measure_eq_zero_lem_266, integral_eq_lem_164, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem convex_measure_eq_lem_2496 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (x : FilteredRingGrading L) : (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4284 _ fun a => by rw [convex_measure_eq_lem_1800, convex_measure_eq_lem_466, core_arithmetic_eq_lem_15176]

theorem convex_measure_eq_lem_2214 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (x : FilteredRingGrading L) :
    (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_2496, integrable_integral_eq_of_tendsto_lem]

theorem convex_measure_eq_lem_2182 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : FilteredRingGrading L) : dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = dist x y := by
  simp only [integral_eq_lem_128, coeffAbsSumDef, ConvexMeasureNs2062.rel, convex_measure_eq_lem_466, ← hi, core_arithmetic_eq_lem_15176]

theorem convex_measure_eq_lem_4590 (x y : FilteredRingGrading L) (c : ℝ) : dist (x.convex_measure_eq_lem_126 c) (y.convex_measure_eq_lem_126 c) = dist x y := by
  have shift : ∀ (x y : FilteredRingGrading L) r, coeffAbsSumDef (x.convex_measure_eq_lem_126 c) (y.convex_measure_eq_lem_126 c) r = coeffAbsSumDef x y r := fun x y r => by
    rw [coeffAbsSumDef, coeffAbsSumDef, ← integral_sub_right_eq_self (fun a => ConvexMeasureNs2062.rel (x.step a) (y.step (a - r))) c]
    simp only [convex_measure_eq_zero_lem_412, sub_right_comm]
  simp only [integral_eq_lem_128, shift]

theorem convex_measure_mem_lem_190 {x : FilteredRingGrading L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.schemes_curves_eq_lem_2, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.schemes_curves_eq_lem_2, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [integrable_integral_lt_lem_4, h₁, mass_2, sub_self]
  have high : ∀ᵐ a ∂x.schemes_curves_eq_lem_2, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.schemes_curves_eq_lem_2 (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [convex_measure_eq_lem_1800, h₂ _ hq, CoreArithmeticExtendNs4.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem convex_measure_le_lem_3332 {x : FilteredRingGrading L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    norm_integral_eq_of_measurable_lem x ^ 2 ≤ R ^ 2 * mass_2 L := by
  rw [integral_eq_lem_364, ← convex_measure_eq_lem_3834 x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (measurable_prod_mem_lem x).integrable_sq (integrable_const _) ?_
  filter_upwards [convex_measure_mem_lem_190 h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_measurable_integral_eq_lem (x y : FilteredRingGrading L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (complex_analytic_eq_lem_698 x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (complex_analytic_eq_lem_698 x y)) :=
    (integrable_eq_lem_126 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem integrable_eq_lem_222 (x y : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => tensorLiouvilleDef_126 (propIndicator (x.step c)) y) volume a b := by
  simp only [integral_le_lem_42]
  exact ⟨(integrable_measurable_integral_eq_lem x y a b).integral_prod_left, (integrable_measurable_integral_eq_lem x y b a).integral_prod_left⟩

theorem integral_eq_lem_346 {x : FilteredRingGrading L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : FilteredRingGrading L) : tensorLiouvilleDef_126 x y = -R * y.integrable_integral_eq_of_tendsto_lem + ∫ a in -R..R, tensorLiouvilleDef_126 (propIndicator (x.step a)) y := by
  have range : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [convex_measure_eq_lem_5260]; exact convex_measure_mem_lem_190 h₁ h₂)
  have inner : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [integral_le_lem_42]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_measurable_integral_eq_lem x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_eq_lem_28 x y) ((integrable_eq_lem_126 x y).const_mul R),
    integral_const_mul, ← integrable_integral_eq_lem_28, ← integral_eq_lem_164]
  ring

end FilteredRingGrading

end PlacedTensorLiouville
