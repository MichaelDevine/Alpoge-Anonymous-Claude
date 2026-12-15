module

public import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_316 (x : FilteredRingGrading L) (S T : L) :
    tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator T) x ≤ tensorLiouvilleDef_126 (propIndicator (S ⊔ T)) x + tensorLiouvilleDef_126 (propIndicator (S ⊓ T)) x := by
  have int := fun U => integrable_le_lem_4 U x
  simp only [integral_le_lem_134]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 (x.step a) S T
  have h₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem sqrt_abs_le_lem_14 (S T : L) : dist (propIndicator S) (propIndicator T) = √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
  rw [← tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]

theorem abs_le_lem_810 (S T : L) (x : FilteredRingGrading L) :
    |tensorLiouvilleDef_126 (propIndicator S) x - tensorLiouvilleDef_126 (propIndicator T) x| ≤ norm_integral_eq_of_measurable_lem x * √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
  rw [convex_measure_eq_lem_500 _ x, convex_measure_eq_lem_500 _ x, ← sqrt_abs_le_lem_14]
  exact abs_le_lem_896 x _ _

private theorem convex_measure_le_lem_98 (S : L) {x y : FilteredRingGrading L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (convex_measure_le_lem_2072 (inf_le_inf_left S (h a))) _

theorem convex_measure_le_lem_376 (S : L) {x y : FilteredRingGrading L} (h : x ≤ y) : tensorLiouvilleDef_126 (propIndicator S) x ≤ tensorLiouvilleDef_126 (propIndicator S) y := by
  rw [integral_le_lem_134, integral_le_lem_134]
  exact integral_mono (integrable_le_lem_4 S x) (integrable_le_lem_4 S y) (convex_measure_le_lem_98 S h)

theorem convex_measure_le_lem_930 {x y : FilteredRingGrading L} (h : x ≤ y) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y := by
  rw [← convex_measure_eq_lem_2104, ← convex_measure_eq_lem_2104, integral_le_lem_134, integral_le_lem_134] at hm
  have ae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_4 ⊤ x) (integrable_le_lem_4 ⊤ y)
    (.of_forall (convex_measure_le_lem_98 ⊤ h)) hm
  refine convex_measure_le_lem_124 (Measure.dense_of_ae ae) fun a ha => ConvexMeasureNs2062.convex_measure_le_lem_460 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem convex_measure_le_lem_3880 (x : FilteredRingGrading L) (S : L) : tensorLiouvilleDef_126 (propIndicator S) x ≤ tensorLiouvilleDef_126 (propIndicator (x.step 0)) x ∧
    (tensorLiouvilleDef_126 (propIndicator (x.step 0)) x ≤ tensorLiouvilleDef_126 (propIndicator S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_le_lem_4 U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (convex_measure_le_lem_2072 inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (convex_measure_le_lem_2072 inf_le_right) _
  simp only [integral_le_lem_134]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := convex_measure_eq_of_integrable_integral_lem_10 (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (ConvexMeasureNs2062.convex_measure_le_lem_1886 (by rw [ConvexMeasureNs2062.rel]; linarith)).trans (x.anti hbc.le)

theorem convex_measure_le_lem_1700 (x : FilteredRingGrading L) (a : ℝ) (S : L) :
    tensorLiouvilleDef_126 (propIndicator S) x - a * val S ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ∧
    (tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ≤ tensorLiouvilleDef_126 (propIndicator S) x - a * val S → S ≤ x.step a) := by
  simpa only [convex_measure_eq_lem_5708, convex_measure_eq_lem_3758, convex_measure_eq_zero_lem_412, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    convex_measure_le_lem_3880 (x.convex_measure_eq_lem_126 (-a)) S

theorem integral_le_lem_48 {x y : FilteredRingGrading L} (h : ∀ a, 0 ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.schemes_curves_eq_lem_2 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).schemes_curves_eq_lem_2 := by
  have val_fld_1504 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (complex_analytic_eq_lem_698 x y) :=
    ((integrable_eq_lem_210 x y).sub (integrable_const c)).pos_part
  have h_eq_hyp_8130 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (complex_analytic_eq_lem_698 x y) :=
    ((integrable_eq_lem_126 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have core_arithmetic_eq_lem_18882 : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (complex_analytic_eq_lem_698 x y) :=
    (((integrable_eq_lem_210 x y).add (integrable_eq_lem_126 x y)).sub (integrable_const c)).pos_part
  rw [convex_measure_eq_zero_lem_898, ← convex_measure_eq_lem_5260 x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [integral_le_lem_42, ← integral_add val_fld_1504 h_eq_hyp_8130]
  refine integral_mono (val_fld_1504.add h_eq_hyp_8130) core_arithmetic_eq_lem_18882 fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
