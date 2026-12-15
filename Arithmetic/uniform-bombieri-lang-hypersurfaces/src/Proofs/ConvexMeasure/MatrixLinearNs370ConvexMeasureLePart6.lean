module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExact
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading

namespace ConvexMeasureExactNs
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {R R' : ℝ}

theorem convex_measure_le_lem_3640 (h : ConvexMeasureExactNs x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem convex_measure_le_lem_586 (h : ConvexMeasureExactNs x R) (hR : R ≤ R') : ConvexMeasureExactNs x R' :=
  ⟨h.convex_measure_le_lem_3640 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem tensor_liouville_le_lem_6 (h : ConvexMeasureExactNs x R) (hm : mass_2 L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [mass_2, h₁, CoreArithmeticExtendNs4.val_bot] at hm
  exact zero_ne_one hm

theorem convex_measure_le_lem_8 (A : ℝ≥0) (x : FilteredRingGrading L) : ConvexMeasureExactNs (x.convex_measure_le_lem_8 A) A :=
  ⟨by simp [convex_measure_le_lem_2954], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [convex_measure_le_lem_2954, this, ha.not_ge]⟩

theorem convex_measure_eq_lem_7608 (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) : ConvexMeasureExactNs (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [convex_measure_prop_lem_1492, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.convex_measure_le_lem_3640 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [convex_measure_prop_lem_1492, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem convex_measure_le_lem_2520 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_1326 {δ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) (a : ℝ) :
    (x.convex_measure_prop_lem δ 0 hδ).step a ≤ x.step a := x.anti (convex_measure_le_lem_2520 hδ a)

theorem convex_measure_prop_lem (h : ConvexMeasureExactNs x R) {δ : ℝ} (hδ : 0 < δ) : ConvexMeasureExactNs (x.convex_measure_prop_lem δ 0 hδ) (R + δ) := by
  refine ⟨h.convex_measure_le_lem_3640 ?_, fun a ha => le_bot_iff.1 ((convex_measure_le_lem_1326 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem convex_measure_finite_lem_6 (h : ConvexMeasureExactNs x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.convex_measure_prop_lem δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [convex_measure_eq_lem_5548]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.convex_measure_le_lem_3640 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem sum_mem_lem_1380 (h : ConvexMeasureExactNs x R) (hR : 0 ≤ R) (S : L) :
    tensorLiouvilleDef_126 x (propIndicator S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [integral_eq_lem_346 hR h.1 h.2, convex_measure_eq_lem_3758, convex_measure_eq_lem_1918]
  ring

end ConvexMeasureExactNs

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_eq_lem_118 (x : FilteredRingGrading L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_right S (x.anti h))

theorem integrable_eq_lem_226 (x : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti h)

theorem convex_measure_le_lem_3950 {x x' y y' : FilteredRingGrading L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [convex_measure_prop_lem_1492, convex_measure_prop_lem_1492]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_le_lem_110 {x y : FilteredRingGrading L} {R : ℝ} (hm : mass_2 L = 1) (hR : 0 ≤ R) (hx : ConvexMeasureExactNs x R)
    (hy : ConvexMeasureExactNs y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := convex_measure_le_lem_66 (propIndicator (⊤ : L)) y x
  have hn : norm_integral_eq_of_measurable_lem (propIndicator (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) zero_le_one, integral_eq_lem_300, one_pow, ← hm, mass_2]
  rw [hn, one_mul, convex_measure_eq_lem_500 _ y, convex_measure_eq_lem_500 _ x, hx.sum_mem_lem_1380 hR, hy.sum_mem_lem_1380 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (integrable_eq_lem_226 y _ _) (integrable_eq_lem_226 x _ _)]
  linarith

theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun n : ℕ => x.convex_measure_le_lem_8 n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.schemes_curves_eq_lem_2) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.schemes_curves_eq_lem_2)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (measurable_prod_mem_lem x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← measurable_abs_integral_le_lem_2, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem cont_abs_lt_lem {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : X) : Continuous (tensorLiouvilleDef_126 x) := by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  fun_prop

private theorem integral_le_of_abs_lem (x : FilteredRingGrading L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.convex_measure_le_lem_8 A).step a = x.step a := by
  rw [abs_lt] at h
  rw [convex_measure_le_lem_2954, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_eq_lem_416 (y : FilteredRingGrading L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem abs_le_lem_892 (x : FilteredRingGrading L) (a : ℝ) : a * val (x.step a) ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) x := by
  refine ge_of_tendsto (((cont_abs_lt_lem _).tendsto x).comp (tendsto_abs_integral_eq_lem x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.convex_measure_le_lem_8 n
  have hy : ConvexMeasureExactNs y n := ConvexMeasureExactNs.convex_measure_le_lem_8 n x
  have e : x.step a = y.step a := (integral_le_of_abs_lem x (by simpa using hn)).symm
  have h₁ := integral_eq_lem_416 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => convex_measure_le_lem_4022 _
  rw [Function.comp, convex_measure_eq_lem_500, e, hy.sum_mem_lem_1380 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable_eq_lem_118 y _ _ a) (integrable_eq_lem_118 y _ a _)]
  linarith

theorem convex_measure_le_lem_2594 (x : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator ⊤) x - tensorLiouvilleDef_126 (propIndicator (x.step a)) x ≤ a * (mass_2 L - val (x.step a)) := by
  refine le_of_tendsto ((((cont_abs_lt_lem _).sub (cont_abs_lt_lem _)).tendsto x).comp (tendsto_abs_integral_eq_lem x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.convex_measure_le_lem_8 n
  have hy : ConvexMeasureExactNs y n := ConvexMeasureExactNs.convex_measure_le_lem_8 n x
  have e : x.step a = y.step a := (integral_le_of_abs_lem x (by simpa using hn)).symm
  have h₁ := integral_eq_lem_416 y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * mass_2 L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (integrable_eq_lem_118 y ⊤ _ _)
      (intervalIntegrable_const (c := mass_2 L)) fun _ _ => convex_measure_le_lem_156 _
  rw [Function.comp, Pi.sub_apply, convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ y, e, hy.sum_mem_lem_1380 n.cast_nonneg, hy.sum_mem_lem_1380 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (integrable_eq_lem_118 y ⊤ _ a) (integrable_eq_lem_118 y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (integrable_eq_lem_118 y (y.step a) _ a) (integrable_eq_lem_118 y (y.step a) a _)]
  change _ - n * mass_2 L - _ ≤ _
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
