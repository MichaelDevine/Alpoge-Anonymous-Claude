module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_eq_lem_2510 (x y : FilteredRingGrading L) (c d : ℝ) :
    complex_analytic_eq_lem_698 (x.convex_measure_eq_lem_126 c) (y.convex_measure_eq_lem_126 d) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1 + c, p.2 + d) := by
  apply convex_measure_eq_lem_4326; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    convex_measure_eq_zero_lem_412, convex_measure_eq_zero_lem_412, ← tendsto_eq_lem_66]
  congr 1; ext p; simp [Prod.le_def]

theorem convex_measure_eq_lem_5954 (x y : FilteredRingGrading L) (c : ℝ) :
    complex_analytic_eq_lem_698 (x.convex_measure_eq_lem_126 c) y = (complex_analytic_eq_lem_698 x y).map fun p => (p.1 + c, p.2) := by
  simpa only [convex_measure_eq_lem_2798, add_zero] using convex_measure_eq_lem_2510 x y c 0

private theorem convex_measure_le_of_measurable_lem_50 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem convex_measure_le_lem_2860 (x y : FilteredRingGrading L) (a : ℝ) :
    complex_analytic_eq_lem_698 (propIndicator (x.step a)) y = (complex_analytic_eq_lem_698 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply convex_measure_eq_lem_4326; intro s b
  rw [map_measureReal_apply ((convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), convex_measure_le_lem_1502]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← measurable_eq_lem_130 x y b]; congr 1
  on_goal 2 => rw [← tendsto_eq_lem_66]; congr 1
  on_goal 3 => rw [bot_inf_eq, CoreArithmeticExtendNs4.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem integral_eq_lem_418 (x y : FilteredRingGrading L) : x.integrable_integral_eq_of_tendsto_lem = ∫ p, p.1 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integrable_integral_eq_lem_28 (x y : FilteredRingGrading L) : y.integrable_integral_eq_of_tendsto_lem = ∫ p, p.2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_2862 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_eq_lem_210 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable (by norm_num)
theorem integrable_eq_lem_126 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_464 x y).integrable (by norm_num)
theorem integrable_eq_lem_28 (x y : FilteredRingGrading L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable_mul (convex_measure_eq_lem_464 x y)

theorem convex_measure_eq_lem_1172 (x y : FilteredRingGrading L) (c : ℝ) : tensorLiouvilleDef_126 (x.convex_measure_eq_lem_126 c) y = tensorLiouvilleDef_126 x y + c * y.integrable_integral_eq_of_tendsto_lem := by
  rw [integral_eq_lem_164, integral_eq_lem_164, convex_measure_eq_lem_5954, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_eq_lem_28 x y) ((integrable_eq_lem_126 x y).const_mul c),
    integral_const_mul, ← integrable_integral_eq_lem_28 x]

theorem convex_measure_eq_lem_5708 (x y : FilteredRingGrading L) (c : ℝ) : tensorLiouvilleDef_126 x (y.convex_measure_eq_lem_126 c) = tensorLiouvilleDef_126 x y + c * x.integrable_integral_eq_of_tendsto_lem := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1172, convex_measure_eq_lem_500]

theorem convex_measure_eq_lem_6068 (c : ℝ) : (0 : FilteredRingGrading L).convex_measure_eq_lem_126 c = const c :=
  FilteredRingGrading.ext (funext fun a => by simp only [convex_measure_eq_zero_lem_412, convex_measure_ne_zero_lem_168, convex_measure_le_lem_3048, sub_nonpos])

theorem convex_measure_eq_lem_1096 (c : ℝ) (y : FilteredRingGrading L) : tensorLiouvilleDef_126 (const c) y = c * y.integrable_integral_eq_of_tendsto_lem := by
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_lem_1172, convex_measure_eq_zero_lem_578, zero_add]

theorem convex_measure_eq_zero_lem_802 (x : FilteredRingGrading L) (c : ℝ) : (x.convex_measure_eq_lem_126 c).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem + c * mass_2 L := by
  rw [integral_eq_lem_418 _ x, convex_measure_eq_lem_5954, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_eq_lem_210 x x) (integrable_const c), measurable_eq_lem_174, ← integral_eq_lem_418, mul_comm]

theorem convex_measure_mem_lem_190 {x : FilteredRingGrading L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.schemes_curves_eq_lem_2, a ∈ Icc (-R) R := by
  have hlo : x.schemes_curves_eq_lem_2 (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, integrable_integral_lt_lem_4, h₁]; simp [mass_2]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a > R, x.schemes_curves_eq_lem_2 (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, convex_measure_eq_lem_1800, h₂ a ha, CoreArithmeticExtendNs4.val_bot]
  have hhi : x.schemes_curves_eq_lem_2 (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => mvpoly_poly_ideal_exists_lem_42 (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem integral_le_lem_12 (t : ℝ≥0) (x : FilteredRingGrading L) : (t • x).integrable_integral_eq_of_tendsto_lem = t * x.integrable_integral_eq_of_tendsto_lem := by
  rw [convex_measure_eq_lem_14, integral_eq_lem_418 _ (tensorLiouvilleDef_6 1 x), convex_measure_eq_lem_6924, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← integral_eq_lem_418]

theorem integral_le_lem_42 (x y : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lem_164, convex_measure_le_lem_2860, integral_map
    ((convex_measure_le_of_measurable_lem_50 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem convex_measure_eq_lem_3612 (S : L) : (propIndicator S).step 1 = S :=
  convex_measure_lt_lem_182 S one_pos le_rfl

theorem convex_measure_eq_lem_240 (x y : FilteredRingGrading L) (a b : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) (propIndicator (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [integral_le_lem_42, measurable_tendsto_mono_eq_lem (propIndicator (y.step b)) x, convex_measure_le_lem_2860,
    integral_map measurable_swap.aemeasurable
      (by exact (convex_measure_le_of_measurable_lem_50 a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((convex_measure_le_of_measurable_lem_50 b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((convex_measure_le_of_measurable_lem_50 a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← tendsto_eq_lem_66,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem convex_measure_eq_lem_1918 (S T : L) : tensorLiouvilleDef_126 (propIndicator S) (propIndicator T) = val (S ⊓ T) := by
  simpa only [convex_measure_eq_lem_3612] using convex_measure_eq_lem_240 (propIndicator S) (propIndicator T) 1 1

theorem abs_eq_zero_lem_96 : propIndicator (⊤ : L) = const 1 :=
  FilteredRingGrading.ext (funext fun a => by
    rw [convex_measure_le_lem_1502, convex_measure_le_lem_3048]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem convex_measure_eq_zero_lem_478 : propIndicator (⊥ : L) = 0 :=
  FilteredRingGrading.ext (funext fun a => by rw [convex_measure_le_lem_1502, convex_measure_ne_zero_lem_168]; split_ifs <;> rfl)

theorem convex_measure_eq_lem_3758 (S : L) : (propIndicator S).integrable_integral_eq_of_tendsto_lem = val S := by
  rw [← one_mul (propIndicator S).integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_1096, ← abs_eq_zero_lem_96, convex_measure_eq_lem_1918, top_inf_eq]

theorem convex_measure_eq_zero_lem_854 : (0 : FilteredRingGrading L).integrable_integral_eq_of_tendsto_lem = 0 := by rw [← convex_measure_eq_zero_lem_478, convex_measure_eq_lem_3758, CoreArithmeticExtendNs4.val_bot]

theorem card_sum_eq_lem_40 (c : ℝ) : (const c : FilteredRingGrading L).integrable_integral_eq_of_tendsto_lem = c * mass_2 L := by
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_zero_lem_802, convex_measure_eq_zero_lem_854, zero_add]

theorem integral_eq_lem_300 (S : L) : norm_integral_eq_of_measurable_lem (propIndicator S) ^ 2 = val S := by
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1918, inf_idem]

theorem integral_eq_lem_364 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x ^ 2 = ∫ a, a ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  rw [← convex_measure_eq_zero_lem_266, integral_eq_lem_164, convex_measure_mem_lem_276, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem convex_measure_eq_lem_2496 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (x : FilteredRingGrading L) :
    (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4284 _ fun a => by rw [convex_measure_eq_lem_1800, convex_measure_eq_lem_466, core_arithmetic_eq_lem_15176]

theorem convex_measure_eq_lem_2214 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (x : FilteredRingGrading L) :
    (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  simp only [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_2496]

theorem convex_measure_eq_lem_2182 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : FilteredRingGrading L) : dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = dist x y := by
  have hl : complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y :=
    convex_measure_eq_lem_4326 _ _ fun a b => by rw [tendsto_eq_lem_66, convex_measure_eq_lem_466, convex_measure_eq_lem_466, ← hi, core_arithmetic_eq_lem_15176]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_eq_lem_174, integral_eq_lem_174, hl]

theorem convex_measure_eq_lem_4590 (x y : FilteredRingGrading L) (c : ℝ) : dist (x.convex_measure_eq_lem_126 c) (y.convex_measure_eq_lem_126 c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_eq_lem_174, integral_eq_lem_174, convex_measure_eq_lem_2510,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem convex_measure_le_lem_3332 {x : FilteredRingGrading L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    norm_integral_eq_of_measurable_lem x ^ 2 ≤ R ^ 2 * mass_2 L := by
  rw [integral_eq_lem_364]
  calc ∫ a, a ^ 2 ∂x.schemes_curves_eq_lem_2 ≤ ∫ _, R ^ 2 ∂x.schemes_curves_eq_lem_2 :=
        integral_mono_ae (measurable_prod_mem_lem x).integrable_sq (integrable_const _)
          ((convex_measure_mem_lem_190 h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * mass_2 L := by rw [integral_const, convex_measure_eq_lem_3834, smul_eq_mul, mul_comm]

private theorem integrable_measurable_integral_eq_lem (x y : FilteredRingGrading L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (complex_analytic_eq_lem_698 x y)) := by
  refine Integrable.mono' (((integrable_eq_lem_126 x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem integrable_eq_lem_222 (x y : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => tensorLiouvilleDef_126 (propIndicator (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [integral_le_lem_42]
  exact (integrable_measurable_integral_eq_lem x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem integral_eq_lem_346 {x : FilteredRingGrading L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : FilteredRingGrading L) : tensorLiouvilleDef_126 x y = -R * y.integrable_integral_eq_of_tendsto_lem + ∫ a in -R..R, tensorLiouvilleDef_126 (propIndicator (x.step a)) y := by
  have hae : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [convex_measure_eq_lem_5260]; exact convex_measure_mem_lem_190 h₁ h₂)
  have core_arithmetic_prop_lem_2620 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [integral_le_lem_42]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (integrable_measurable_integral_eq_lem x y (-R) R), integral_congr_ae (hae.mono fun p hp => core_arithmetic_prop_lem_2620 p hp),
    integral_add (integrable_eq_lem_28 x y) ((integrable_eq_lem_126 x y).const_mul R),
    integral_const_mul, ← integrable_integral_eq_lem_28, integral_eq_lem_164]
  ring

end FilteredRingGrading

end PlacedTensorLiouville
