module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoIntegralEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpIntegralLe

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1274
open CoreArithmeticNs3666

private theorem integrable_abs_integral_eq_lem (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integral_eq_lem_352 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = integralDef_20 d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [integralDef_20, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem integral_eq_lem_470 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (integralDef_20 d ϑ + integralDef_20 d ϑ) = d ^ 2 := by
  have anti : Antitone (integralDef_20 d) := fun ϑ h_step_hyp_49074 h =>
    integral_mono (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (integrable_abs_integral_eq_lem d) _) (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (integrable_abs_integral_eq_lem d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrable_prop_lem_10 anti (exp_integral_le_lem_8 d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (ConvexMeasureNs1162.integrable_exp_integral_eq_lem_2 (by fun_prop) (integrable_abs_integral_eq_lem d)
    (by simp only [integral_eq_lem_352]; exact int.add int)).2
  simp only [integral_eq_lem_352, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_eq_lem_426 (y : FilteredRingGrading L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 y 0 = ∫ a, max (a - ϑ) 0 ∂y.schemes_curves_eq_lem_2 := by
  have e := FilteredRingGrading.convex_measure_eq_lem_6924 1 0 y y
  rw [FilteredRingGrading.convex_measure_eq_lem_7410, FilteredRingGrading.convex_measure_eq_lem_2218, ← FilteredRingGrading.convex_measure_eq_lem_136] at e
  rw [e, FilteredRingGrading.schemes_curves_eq_lem_2, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem convex_measure_eq_of_integral_lem_4 {y : FilteredRingGrading L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.schemes_curves_eq_lem_2 = integralDef_20 d ϑ) :
    y.schemes_curves_eq_lem_2 = (gaussianReal 0 1).map fun z => d * z := by
  refine ConvexMeasureNs1162.convex_measure_eq_of_integrable_integral_lem_8 ((FilteredRingGrading.measurable_prod_mem_lem y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_abs_integral_eq_lem d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), integralDef_20]

theorem convex_measure_ne_zero_lem_102 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = IsAbsLePred54 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem convex_measure_eq_zero_lem_1060 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem convex_measure_eq_of_abs_lem_14 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x y : X} {ξ : ℝ≥0}
    (hn : norm_integral_eq_of_measurable_lem y = ξ * norm_integral_eq_of_measurable_lem x) (hd : dist y x = |(ξ : ℝ) - 1| * norm_integral_eq_of_measurable_lem x) : y = ξ • x := by
  have prod := abs_le_lem_16 y x
  have sq := abs_le_lem_16 y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_6884, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end PlacedTensorLiouville.ConvexMeasureNs1274
