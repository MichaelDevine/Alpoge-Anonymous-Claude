module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section h_step_hyp_35464
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include core_arithmetic_eq_lem_15176 in
private theorem convex_measure_le_lem_512 (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (core_arithmetic_eq_lem_15176 _).ge.trans (convex_measure_le_lem_2072 (f.mono.map_inf_le S T))

include core_arithmetic_eq_lem_15176 in
private theorem convex_measure_le_lem_1480 (S : L) (y : FilteredRingGrading L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [core_arithmetic_eq_lem_15176 S]
  exact sub_le_sub_right (convex_measure_le_lem_512 f core_arithmetic_eq_lem_15176 _ _) _

private theorem convex_measure_le_lem_2046 (S : L) (y : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator S) y ≤ tensorLiouvilleDef_126 (propIndicator (f S)) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) := by
  rw [integral_le_lem_134, integral_le_lem_134]
  exact integral_mono (integrable_le_lem_4 _ _) (integrable_le_lem_4 _ _) (convex_measure_le_lem_1480 f core_arithmetic_eq_lem_15176 S y)

private theorem convex_measure_le_lem_3522 (x y : FilteredRingGrading L) (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (x.step a)) y - (if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ≤
    tensorLiouvilleDef_126 (propIndicator (f (x.step a))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) - if a ≤ 0 then (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y).integrable_integral_eq_of_tendsto_lem else 0 := by
  rw [convex_measure_eq_lem_2214]
  exact sub_le_sub_right (convex_measure_le_lem_2046 f core_arithmetic_eq_lem_15176 ht _ y) _

theorem convex_measure_le_lem_168 (x y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ∧ norm_integral_eq_of_measurable_lem (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = norm_integral_eq_of_measurable_lem x := by
  refine ⟨?_, (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [integral_eq_lem_364, integral_eq_lem_364, convex_measure_eq_lem_2496])⟩
  rw [integrable_integral_le_lem_6, integrable_integral_le_lem_6]
  exact integral_mono (integrable_le_lem_10 _ _) (integrable_le_lem_10 _ _) (convex_measure_le_lem_3522 f core_arithmetic_eq_lem_15176 ht x y)

private theorem convex_measure_eq_lem_2412 {S : L} {y : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (propIndicator (f S)) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 (propIndicator S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [integral_le_lem_134, integral_le_lem_134] at h
  have ae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_4 S y) (integrable_le_lem_4 (f S) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y))
    (.of_forall (convex_measure_le_lem_1480 f core_arithmetic_eq_lem_15176 S y)) h
  refine convex_measure_eq_of_tendsto_lem_6 (ae.mono fun c hc => ?_) (tendsto_lt_lem_2 S y b)
    (tendsto_lt_lem_2 (f S) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) b)
  simpa only [core_arithmetic_eq_lem_15176 S, sub_left_inj] using hc

theorem convex_measure_eq_lem_1730 {x y : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 x y) :
    complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_le_lem_6, integrable_integral_le_lem_6] at h
  have ae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_10 x y) (integrable_le_lem_10 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y))
    (.of_forall (convex_measure_le_lem_3522 f core_arithmetic_eq_lem_15176 ht x y)) h
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [tendsto_eq_lem_66]
  refine convex_measure_eq_lem_2412 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_of_tendsto_lem_6 (ae.mono fun c hc => ?_) (tendsto_lt_lem_10 x y a)
    (tendsto_lt_lem_10 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) a)).ge b
  simpa only [convex_measure_eq_lem_2214, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include core_arithmetic_eq_lem_15176 hi in
private theorem abs_le_lem_1044 {a b : L} (h : f a ≤ f b) : a ≤ b :=
  ConvexMeasureNs2062.convex_measure_le_lem_1886 (by rw [ConvexMeasureNs2062.rel, ← core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_15176 (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem abs_le_lem_1594 : range (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (abs_le_lem_1044 f core_arithmetic_eq_lem_15176 hi e.le).antisymm (abs_le_lem_1044 f core_arithmetic_eq_lem_15176 hi e.ge)
  have anti : Antitone s := fun a b hab => abs_le_lem_1044 f core_arithmetic_eq_lem_15176 hi (by rw [hs, hs]; exact y.anti hab)
  have IsSumZmodLePred8 : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, one_mul]
  have h_step_hyp_56262 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, core_arithmetic_eq_lem_15176]
  have sum_mem_lem_2074 : mass_2 L = mass_2 L' := by rw [mass_2, mass_2, ← core_arithmetic_eq_lem_15176, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, FilteredRingGrading.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 f.mono IsSumZmodLePred8 dir]
    simp only [hs]
  · rw [CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_8 f.mono IsSumZmodLePred8 anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 f.mono IsSumZmodLePred8 anti.directed_ge, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
    simpa only [hs] using y.bot
  · simpa only [h_step_hyp_56262] using y.integrable_eq_fld
  · simpa only [h_step_hyp_56262, sum_mem_lem_2074] using y.integrable_eq_fld_6
end h_step_hyp_35464

section h_step_hyp_5982
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C : ℝ)
  (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem convex_measure_le_lem_3106 (x y : FilteredRingGrading L) {r : ℝ} (hr : 0 ≤ r) :
    coeffAbsSumDef (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x) (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb y) r ≤ C * coeffAbsSumDef x y r := by
  rw [coeffAbsSumDef, coeffAbsSumDef, ← integral_const_mul]
  refine integral_mono (integrable_integral_eq_lem_6 _ _ r hr) ((integrable_integral_eq_lem_6 x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (convex_measure_le_lem_2072 (f.mono.map_inf_le _ _)) _).trans (core_arithmetic_eq_lem_15176 _ _ inf_le_left)

theorem convex_measure_le_lem_1036 (x y : FilteredRingGrading L) : dist (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x) (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _))
  rw [integral_eq_lem_128, integral_eq_lem_128, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrable_eq_lem_38 _ _).add (integrable_eq_lem_38 _ _))
    (((integrable_eq_lem_38 x y).add (integrable_eq_lem_38 y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (convex_measure_le_lem_3106 f C core_arithmetic_eq_lem_15176 ht hb x y (le_of_lt hr)) (convex_measure_le_lem_3106 f C core_arithmetic_eq_lem_15176 ht hb y x (le_of_lt hr))

end h_step_hyp_5982

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
