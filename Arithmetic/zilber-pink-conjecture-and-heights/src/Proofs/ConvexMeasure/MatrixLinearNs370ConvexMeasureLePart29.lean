module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading

namespace ConvexMeasureExactNs
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {R R' : ℝ}

theorem convex_measure_le_lem_3640 (h : ConvexMeasureExactNs x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem convex_measure_le_lem_586 (h : ConvexMeasureExactNs x R) (hR : R ≤ R') : ConvexMeasureExactNs x R' :=
  ⟨h.convex_measure_le_lem_3640 (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem tensor_liouville_le_lem_6 (h : ConvexMeasureExactNs x R) (hm : mass_2 L = 1) : 0 ≤ R := by
  by_contra! hR
  have : mass_2 L = 0 := by rw [mass_2, ← h.1, h.2 (-R) (by linarith), CoreArithmeticExtendNs4.val_bot]
  linarith

theorem convex_measure_le_lem_8 (A : ℝ≥0) (x : FilteredRingGrading L) : ConvexMeasureExactNs (x.convex_measure_le_lem_8 A) A := by
  refine ⟨by simp [convex_measure_le_lem_2954], fun a ha => ?_⟩
  simp [convex_measure_le_lem_2954, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem convex_measure_eq_lem_7608 (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) : ConvexMeasureExactNs (x ⊞₂ y) (2 * R) := by
  simp only [ConvexMeasureExactNs, convex_measure_le_lem_2362, core_arithmetic_eq_of_sum_lem_30]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.convex_measure_le_lem_3640 (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem convex_measure_le_lem_2520 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem convex_measure_le_lem_1710 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_1326 {δ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) (a : ℝ) :
    (x.convex_measure_prop_lem δ 0 hδ).step a ≤ x.step a :=
  x.anti (convex_measure_le_lem_2520 hδ a)

theorem convex_measure_prop_lem (h : ConvexMeasureExactNs x R) {δ : ℝ} (hδ : 0 < δ) : ConvexMeasureExactNs (x.convex_measure_prop_lem δ 0 hδ) (R + δ) := by
  simp only [ConvexMeasureExactNs, convex_measure_eq_lem_5548]
  exact ⟨h.convex_measure_le_lem_3640 (by linarith [convex_measure_le_lem_1710 hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [convex_measure_le_lem_2520 hδ a])⟩

theorem convex_measure_finite_lem_6 (h : ConvexMeasureExactNs x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.convex_measure_prop_lem δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [convex_measure_eq_lem_5548]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.convex_measure_le_lem_3640 h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem sum_mem_lem_1380 (h : ConvexMeasureExactNs x R) (hR : 0 ≤ R) (S : L) :
    tensorLiouvilleDef_126 x (propIndicator S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [integral_eq_lem_346 hR h.1 h.2, convex_measure_eq_lem_3758]
  simp only [convex_measure_eq_lem_1918]
  ring

end ConvexMeasureExactNs

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_eq_lem_118 (x : FilteredRingGrading L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (inf_le_inf_right S (x.anti h))

theorem integrable_eq_lem_226 (x : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (x.anti h)

theorem convex_measure_le_lem_3950 {x x' y y' : FilteredRingGrading L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [convex_measure_le_lem_2362, core_arithmetic_eq_of_sum_lem_30]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem integral_le_lem_110 {x y : FilteredRingGrading L} {R : ℝ} (hm : mass_2 L = 1) (hR : 0 ≤ R)
    (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : norm_integral_eq_of_measurable_lem (propIndicator (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem (propIndicator (⊤ : L))), (integral_eq_lem_300 (⊤ : L)).trans hm]
  have key := convex_measure_le_lem_66 (propIndicator (⊤ : L)) y x
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ x, hy.sum_mem_lem_1380 hR, hx.sum_mem_lem_1380 hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (integrable_eq_lem_226 y _ _)
    (integrable_eq_lem_226 x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun n : ℕ => x.convex_measure_le_lem_8 n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.convex_measure_le_lem_8 n) ^ 2) atTop (𝓝 0) := by
    simp only [measurable_abs_integral_le_lem_2, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (measurable_prod_mem_lem x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem cont_abs_lt_lem {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : X) : Continuous (tensorLiouvilleDef_126 x) := by
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126 CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
  fun_prop

private theorem integral_eq_lem_168 (x : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.schemes_curves_eq_lem_2 := by
  rw [integral_le_lem_42, convex_measure_mem_lem_276, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem abs_le_lem_892 (x : FilteredRingGrading L) (a : ℝ) :
    a * val (x.step a) ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) x := by
  rw [integral_eq_lem_168, ← convex_measure_eq_lem_1800, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((measurable_prod_mem_lem x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem convex_measure_le_lem_2594 (x : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator ⊤) x - tensorLiouvilleDef_126 (propIndicator (x.step a)) x ≤ a * (mass_2 L - val (x.step a)) := by
  have hi := (measurable_prod_mem_lem x).integrable one_le_two
  rw [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul, integrable_integral_eq_of_tendsto_lem, integral_eq_lem_168,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← integrable_integral_lt_lem_4, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end PlacedTensorLiouville.MatrixLinearNs370
