module

public import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_316 (x : FilteredRingGrading L) (S T : L) :
    tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator T) x ≤ tensorLiouvilleDef_126 (propIndicator (S ⊔ T)) x + tensorLiouvilleDef_126 (propIndicator (S ⊓ T)) x := by
  have i := fun U : L => integrable_le_lem_4 U x
  simp only [integral_le_lem_134]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (L := L) S T]

theorem sqrt_abs_le_lem_14 (S T : L) : dist (propIndicator S) (propIndicator T) = √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
  rw [← tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]

theorem abs_le_lem_810 (S T : L) (x : FilteredRingGrading L) :
    |tensorLiouvilleDef_126 (propIndicator S) x - tensorLiouvilleDef_126 (propIndicator T) x| ≤ norm_integral_eq_of_measurable_lem x * √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
  rw [convex_measure_eq_lem_500 (propIndicator S), convex_measure_eq_lem_500 (propIndicator T), ← sqrt_abs_le_lem_14]
  exact abs_le_lem_896 x _ _

theorem convex_measure_le_lem_376 (S : L) {x y : FilteredRingGrading L} (h : x ≤ y) : tensorLiouvilleDef_126 (propIndicator S) x ≤ tensorLiouvilleDef_126 (propIndicator S) y := by
  rw [integral_le_lem_134, integral_le_lem_134]
  exact integral_mono (integrable_le_lem_4 S x) (integrable_le_lem_4 S y) fun a =>
    sub_le_sub_right (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (inf_le_inf_left S (h a))) _

theorem convex_measure_le_lem_930 {x y : FilteredRingGrading L} (h : x ≤ y) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y := by
  have key := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_4 ⊤ x) (integrable_le_lem_4 ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← integral_le_lem_134, ← integral_le_lem_134, convex_measure_eq_lem_2104, convex_measure_eq_lem_2104])
  exact FilteredRingGrading.ext (funext fun a => ConvexMeasureNs2062.convex_measure_le_lem_460 (h a) (convex_measure_eq_of_tendsto_lem_6
    (key.mono fun a ha => by simpa using ha) (tendsto_lt_lem_12 x a)
    (tendsto_lt_lem_12 y a)).ge)

private theorem convex_measure_le_lem_730 (x : FilteredRingGrading L) (S : L) : tensorLiouvilleDef_126 (propIndicator S) x ≤ tensorLiouvilleDef_126 (propIndicator (x.step 0)) x ∧
    (tensorLiouvilleDef_126 (propIndicator (x.step 0)) x ≤ tensorLiouvilleDef_126 (propIndicator S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), ConvexMeasureNs2062.core_arithmetic_le_lem_3852 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), ConvexMeasureNs2062.core_arithmetic_le_lem_3852 inf_le_right]
  rw [integral_le_lem_134, integral_le_lem_134]
  refine ⟨integral_mono (integrable_le_lem_4 _ x) (integrable_le_lem_4 _ x) hle,
    fun h => ?_⟩
  have hae := convex_measure_eq_of_integrable_integral_lem_10 (integrable_le_lem_4 S x) (integrable_le_lem_4 _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (ConvexMeasureNs2062.convex_measure_le_lem_460 inf_le_left (convex_measure_le_of_tendsto_lem_30
    (hae.mono fun b hb polynomial_rings_eq_lem_496 => by simpa [polynomial_rings_eq_lem_496.le, inf_eq_left.2 (x.anti polynomial_rings_eq_lem_496.le)] using hb.ge)
    tendsto_const_nhds (tendsto_lt_lem_2 S x 0)))

theorem convex_measure_le_lem_1700 (x : FilteredRingGrading L) (a : ℝ) (S : L) :
    tensorLiouvilleDef_126 (propIndicator S) x - a * val S ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ∧
    (tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ≤ tensorLiouvilleDef_126 (propIndicator S) x - a * val S → S ≤ x.step a) := by
  simpa [convex_measure_eq_lem_5708, convex_measure_eq_lem_3758, sub_eq_add_neg] using convex_measure_le_lem_730 (x.convex_measure_eq_lem_126 (-a)) S

theorem integral_le_lem_48 {x y : FilteredRingGrading L} (h : ∀ a, 0 ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.schemes_curves_eq_lem_2 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).schemes_curves_eq_lem_2 := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [convex_measure_eq_zero_lem_898, ← convex_measure_eq_lem_5260 x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have core_arithmetic_le_lem_4728 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (complex_analytic_eq_lem_698 x y) :=
    ((integrable_eq_lem_210 x y).sub (integrable_const c)).pos_part
  have core_arithmetic_le_lem_2850 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (complex_analytic_eq_lem_698 x y) :=
    (integrable_eq_lem_126 x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂complex_analytic_eq_lem_698 x y
      ≤ ∫ p, max (p.1 - c) 0 ∂complex_analytic_eq_lem_698 x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂complex_analytic_eq_lem_698 x y :=
        le_add_of_nonneg_right (by rw [← integral_le_lem_42]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂complex_analytic_eq_lem_698 x y :=
        (integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂complex_analytic_eq_lem_698 x y := integral_mono (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850)
        (((integrable_eq_lem_210 x y).add (integrable_eq_lem_126 x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
