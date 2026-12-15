module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoIntegralEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpIntegralLePart2

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1274
open CoreArithmeticNs3666

private theorem integrable_abs_integral_eq_lem (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem integral_eq_lem_352 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = integralDef_20 d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [integralDef_20, gaussianReal_map_neg]

theorem integral_eq_lem_470 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (integralDef_20 d ϑ + integralDef_20 d ϑ) = d ^ 2 := by
  have cut := ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (integrable_abs_integral_eq_lem d)
  have one : IntegrableOn (integralDef_20 d) (Ioi 0) := integrable_prop_lem_10
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (exp_integral_le_lem_8 d) fun _ => le_rfl
  have key := ConvexMeasureNs1162.integrable_exp_integral_eq_lem_2 (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (integrable_abs_integral_eq_lem d) (by simp only [integral_eq_lem_352]; exact one.add one)
  have log_sum_prod_exists_lem : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [integral_eq_lem_352, mul_pow, integral_const_mul, log_sum_prod_exists_lem, mul_one] at key
  exact key.2.symm

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_eq_lem_426 (y : FilteredRingGrading L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 y 0 = ∫ a, max (a - ϑ) 0 ∂y.schemes_curves_eq_lem_2 := by
  have e : FilteredRingGrading.complex_analytic_eq_lem_698 y 0 = y.schemes_curves_eq_lem_2.map fun a => (a, 0) := FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs with hb <;> simp [hb, ← FilteredRingGrading.convex_measure_eq_lem_1800, CoreArithmeticExtendNs4.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem convex_measure_eq_of_integral_lem_4 {y : FilteredRingGrading L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.schemes_curves_eq_lem_2 = integralDef_20 d ϑ) :
    y.schemes_curves_eq_lem_2 = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_5260 y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (FilteredRingGrading.integrable_eq_lem_210 y y)
  refine ConvexMeasureNs1162.convex_measure_eq_of_integrable_integral_lem_8 int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_abs_integral_eq_lem d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), integralDef_20]

theorem convex_measure_ne_zero_lem_102 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = IsAbsLePred54 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem convex_measure_eq_zero_lem_1060 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem convex_measure_eq_of_abs_lem_14 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x y : X} {ξ : ℝ≥0}
    (hn : norm_integral_eq_of_measurable_lem y = ξ * norm_integral_eq_of_measurable_lem x) (hd : dist y x = |(ξ : ℝ) - 1| * norm_integral_eq_of_measurable_lem x) : y = ξ • x := by
  have h := convex_measure_eq_lem_5064 ξ y x
  simp only [tensorLiouvilleDef_126, convex_measure_eq_lem_6884, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end PlacedTensorLiouville.ConvexMeasureNs1274
