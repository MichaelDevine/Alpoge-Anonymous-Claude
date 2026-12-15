module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_254 {M : Type*} [Lattice M] [ConvexMeasureNs2062 M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  ConvexMeasureNs2062.strict.monotone h

section h_step_hyp_35464
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include core_arithmetic_eq_lem_15176 in
private theorem convex_measure_le_lem_1480 (S : L) (y : FilteredRingGrading L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := convex_measure_le_lem_254 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [core_arithmetic_eq_lem_15176 S, core_arithmetic_eq_lem_15176 (S ⊓ y.step b)]

private theorem convex_measure_eq_lem_2214 (y : FilteredRingGrading L) : (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, core_arithmetic_eq_lem_15176]
  rw [← convex_measure_eq_lem_2104, ← convex_measure_eq_lem_2104, integral_le_lem_134, integral_le_lem_134]
  simp only [convex_measure_eq_lem_466, top_inf_eq, core_arithmetic_eq_lem_15176, htop]

private theorem convex_measure_le_lem_3522 (x y : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) y - (if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ≤
    tensorLiouvilleDef_126 (propIndicator (f (x.step a))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) - if a ≤ 0 then (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y).integrable_integral_eq_of_tendsto_lem else 0 := by
  have : tensorLiouvilleDef_126 (propIndicator (x.step a)) y ≤ tensorLiouvilleDef_126 (propIndicator (f (x.step a))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) := by
    rw [integral_le_lem_134, integral_le_lem_134]
    refine integral_mono (integrable_le_lem_4 _ _) (integrable_le_lem_4 _ _) fun b => ?_
    exact convex_measure_le_lem_1480 f core_arithmetic_eq_lem_15176 _ y b
  rw [convex_measure_eq_lem_2214]
  split_ifs <;> linarith

include core_arithmetic_eq_lem_15176 in
private theorem convex_measure_eq_lem_7294 (x : FilteredRingGrading L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), core_arithmetic_eq_lem_15176]

theorem convex_measure_le_lem_168 (x y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ∧ norm_integral_eq_of_measurable_lem (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = norm_integral_eq_of_measurable_lem x := by
  refine ⟨?_, ?_⟩
  · rw [integrable_integral_le_lem_6 x y, integrable_integral_le_lem_6 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x)]
    refine integral_mono (integrable_le_lem_10 _ _) (integrable_le_lem_10 _ _) fun a => ?_
    exact convex_measure_le_lem_3522 f core_arithmetic_eq_lem_15176 ht x y a
  · have ideal_mem_lem_130 : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = tensorLiouvilleDef_126 x x := by
      rw [integrable_integral_le_lem_6, integrable_integral_le_lem_6 x x]
      simp only [integral_le_lem_134, convex_measure_eq_lem_466, convex_measure_eq_lem_2214, convex_measure_eq_lem_7294 f core_arithmetic_eq_lem_15176 x, core_arithmetic_eq_lem_15176]
    simpa [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_728] using ideal_mem_lem_130

private theorem convex_measure_eq_lem_2412 {S : L} {y : FilteredRingGrading L}
    (h : tensorLiouvilleDef_126 (propIndicator (f S)) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 (propIndicator S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [integral_le_lem_134, integral_le_lem_134] at h
  have hae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_4 S y)
    (integrable_le_lem_4 (f S) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y))
    (Eventually.of_forall fun b => convex_measure_le_lem_1480 f core_arithmetic_eq_lem_15176 S y b) h
  have h_step_hyp_3024 : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [core_arithmetic_eq_lem_15176] at hc
    split_ifs at hc <;> linarith
  exact convex_measure_eq_of_tendsto_lem_6 h_step_hyp_3024 (tendsto_lt_lem_2 S y b)
    (tendsto_lt_lem_2 (f S) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) b)

theorem convex_measure_eq_lem_1730 {x y : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 x y) :
    complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_le_lem_6 x y, integrable_integral_le_lem_6 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x)] at h
  have hae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_10 x y) (integrable_le_lem_10 _ _)
    (Eventually.of_forall fun a => by simpa only [convex_measure_eq_lem_466] using convex_measure_le_lem_3522 f core_arithmetic_eq_lem_15176 ht x y a) h
  have h_step_hyp_3024 : (fun a => tensorLiouvilleDef_126 (propIndicator (x.step a)) y) =ᵐ[volume]
      fun a => tensorLiouvilleDef_126 (propIndicator ((convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).step a)) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) := by
    filter_upwards [hae] with a ha
    rw [convex_measure_eq_lem_2214] at ha
    split_ifs at ha <;> linarith
  refine (convex_measure_eq_lem_4326 x y fun a b => ?_).symm
  rw [tendsto_eq_lem_66]
  exact (convex_measure_eq_lem_2412 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_of_tendsto_lem_6 h_step_hyp_3024 (tendsto_lt_lem_10 x y a)
    (tendsto_lt_lem_10 _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem abs_le_lem_1594 : range (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, convex_measure_eq_lem_466]⟩, fun hy => ?_⟩
  choose g hg using hy
  have zmodDef_48 : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, core_arithmetic_eq_lem_15176]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| ConvexMeasureNs2062.convex_measure_le_lem_460 inf_le_left
    (by rw [zmodDef_48, ← core_arithmetic_eq_lem_15176 (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have h_sum_hyp_258 : mass_2 L = mass_2 L' := by rw [mass_2, mass_2, ← ht, core_arithmetic_eq_lem_15176]
  refine ⟨FilteredRingGrading.convexMeasureDef_16 g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, FilteredRingGrading.ext (funext hg)⟩
  · refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [zmodDef_48]
    exact ge_of_tendsto (tendsto_lt_lem_12 y a)
      (eventually_nhdsWithin_of_forall fun b hb => zmodDef_48 b ▸ convex_measure_le_lem_254 (iInf₂_le b hb))
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (h_sum_hyp_258 ▸ le_of_tendsto (tendsto_mono_eq_lem y) (.of_forall fun n => ?_))
    exact zmodDef_48 (-n) ▸ convex_measure_le_lem_254 (le_iSup g _)
  · have hlim := CoreArithmeticExtendNs4.tendsto_eq_lem_404 y.anti
    rw [y.bot, CoreArithmeticExtendNs4.val_bot] at hlim
    exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 <|
      ge_of_tendsto hlim (.of_forall fun c => zmodDef_48 c ▸ convex_measure_le_lem_254 (iInf_le g c))
  · simpa only [zmodDef_48] using y.integrable_eq_fld
  · simpa only [zmodDef_48, h_sum_hyp_258] using y.integrable_eq_fld_6
end h_step_hyp_35464

section h_step_hyp_5982
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C : ℝ)
  (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include core_arithmetic_eq_lem_15176 in
private theorem convex_measure_le_of_mono_lem (S T : L) : ConvexMeasureNs2062.rel (f S) (f T) ≤ C * ConvexMeasureNs2062.rel S T := by
  unfold ConvexMeasureNs2062.rel
  linarith [convex_measure_le_lem_254 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    core_arithmetic_eq_lem_15176 S (S ⊓ T) inf_le_left]

private theorem convex_measure_le_lem_3106 (x y : FilteredRingGrading L) {r : ℝ} (hr : 0 ≤ r) :
    coeffAbsSumDef (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x) (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb y) r ≤ C * coeffAbsSumDef x y r := by
  unfold coeffAbsSumDef
  rw [← integral_const_mul]
  exact integral_mono (FilteredRingGrading.integrable_integral_eq_lem_6 _ _ r hr) ((FilteredRingGrading.integrable_integral_eq_lem_6 x y r hr).const_mul C)
    fun a => convex_measure_le_of_mono_lem f C core_arithmetic_eq_lem_15176 (x.step a) (y.step (a - r))

theorem convex_measure_le_lem_1036 (x y : FilteredRingGrading L) :
    dist (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x) (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
        (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
  rw [integral_eq_lem_128, integral_eq_lem_128, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_eq_lem_38 _ _).add (integrable_eq_lem_38 _ _))
    (((integrable_eq_lem_38 x y).add (integrable_eq_lem_38 y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [convex_measure_le_lem_3106 f C core_arithmetic_eq_lem_15176 ht hb x y hr.le, convex_measure_le_lem_3106 f C core_arithmetic_eq_lem_15176 ht hb y x hr.le]

end h_step_hyp_5982

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
