module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart26
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_abs_integral_eq_lem (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable_mul (convex_measure_eq_lem_464 x y)

theorem integral_eq_lem_446 (x : FilteredRingGrading L) : integralDef_34 x x = ∫ a, a ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  rw [integralDef_34, convex_measure_mem_lem_276, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem integral_eq_lem_24 (x y : FilteredRingGrading L) : integralDef_34 x x = ∫ p, p.1 ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lem_446, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_eq_lem_56 (x y : FilteredRingGrading L) : integralDef_34 y y = ∫ p, p.2 ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lem_446, ← convex_measure_eq_lem_2862 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integral_eq_lem_240 (x y : FilteredRingGrading L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂complex_analytic_eq_lem_698 x y = α * integralDef_34 x x + β * integralDef_34 y y + γ * integralDef_34 x y := by
  have h₁ := (convex_measure_eq_lem_2558 x y).integrable_sq.const_mul α
  have h₂ := (convex_measure_eq_lem_464 x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (complex_analytic_eq_lem_698 x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_abs_integral_eq_lem x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← integral_eq_lem_24, ← integral_eq_lem_56, ← integralDef_34]

theorem integral_eq_lem_264 (x y : FilteredRingGrading L) : dist x y ^ 2 = integralDef_34 x x + integralDef_34 y y - 2 * integralDef_34 x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂complex_analytic_eq_lem_698 x y := by
        rw [integral_eq_lem_174]; congr 1; ext p; ring
    _ = integralDef_34 x x + integralDef_34 y y - 2 * integralDef_34 x y := by rw [integral_eq_lem_240]; ring

theorem convex_measure_eq_lem_3746 (s t : ℝ≥0) (x y : FilteredRingGrading L) : integralDef_34 (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t y) = s * t * integralDef_34 x y := by
  rw [integralDef_34, convex_measure_eq_lem_6924, integral_map (by fun_prop) (by fun_prop), integralDef_34, ← integral_const_mul]
  congr 1; ext p; ring

theorem convex_measure_eq_lem_7410 (x : FilteredRingGrading L) : tensorLiouvilleDef_6 1 x = x := by ext a; simp [convex_measure_eq_zero_lem_1130]

theorem convex_measure_eq_lem_2218 (x : FilteredRingGrading L) : tensorLiouvilleDef_6 0 x = const 0 := by ext a; simp [convex_measure_eq_zero_lem_1130]

theorem convex_measure_eq_zero_lem_72 (t : ℝ≥0) (x y : FilteredRingGrading L) : integralDef_34 x (tensorLiouvilleDef_6 t y) = t * integralDef_34 x y := by
  simpa [convex_measure_eq_lem_7410] using convex_measure_eq_lem_3746 1 t x y

theorem convex_measure_eq_zero_lem_1078 (x : FilteredRingGrading L) : integralDef_34 x (const 0) = 0 := by
  simpa [convex_measure_eq_lem_2218] using convex_measure_eq_zero_lem_72 0 x x

theorem convex_measure_eq_lem_5044 (x : FilteredRingGrading L) : dist x (const 0) ^ 2 = integralDef_34 x x := by
  rw [integral_eq_lem_264, convex_measure_eq_zero_lem_1078, convex_measure_eq_zero_lem_1078]; ring

theorem integral_eq_lem_400 (x y : FilteredRingGrading L) : integralDef_34 (core_arithmetic_prop_lem_8 x y) (core_arithmetic_prop_lem_8 x y) = integralDef_34 x x + integralDef_34 y y + 2 * integralDef_34 x y := by
  calc integralDef_34 (core_arithmetic_prop_lem_8 x y) (core_arithmetic_prop_lem_8 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂complex_analytic_eq_lem_698 x y := by
        rw [integral_eq_lem_446, convex_measure_eq_lem_6668, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = integralDef_34 x x + integralDef_34 y y + 2 * integralDef_34 x y := by rw [integral_eq_lem_240]; ring

theorem integral_eq_lem_238 (x y : FilteredRingGrading L) : integralDef_34 x (core_arithmetic_prop_lem_8 x y) = integralDef_34 x x + integralDef_34 x y := by
  calc integralDef_34 x (core_arithmetic_prop_lem_8 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂complex_analytic_eq_lem_698 x y := by
        rw [integralDef_34, convex_measure_eq_lem_6124, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = integralDef_34 x x + integralDef_34 x y := by rw [integral_eq_lem_240]; ring

theorem convex_measure_mem_lem_2 : CoreArithmeticNs176 (FilteredRingGrading L) := by
  have := matrix_exists_of_lin_indep_lem (L := L)
  refine CoreArithmeticNs176.convex_measure_prop_lem_1622 abs_eq_lem_1412 fun x hx y hy => ⟨tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y), fun z _ => ?_⟩
  have h_eq_hyp_7992 := convex_measure_le_lem_870 z hx hy
  rw [integral_eq_lem_264, integral_eq_lem_264, integral_eq_lem_264, integral_eq_lem_264, convex_measure_eq_lem_3746, convex_measure_eq_zero_lem_72, integral_eq_lem_400]
  push_cast
  linarith

theorem core_arithmetic_lt_lem_326 (s t : ℝ≥0) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 (s * t) x = tensorLiouvilleDef_6 s (tensorLiouvilleDef_6 t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, convex_measure_eq_lem_2218, convex_measure_eq_lem_2218]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, convex_measure_eq_lem_2218, convex_measure_le_lem_3558 hs, convex_measure_le_lem_3048, convex_measure_le_lem_3048]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [convex_measure_le_lem_3558 (mul_ne_zero hs ht), convex_measure_le_lem_3558 hs, convex_measure_le_lem_3558 ht, NNReal.coe_mul, div_div]

theorem abs_eq_lem_584 (t : ℝ≥0) (x y : FilteredRingGrading L) : dist (tensorLiouvilleDef_6 t x) (tensorLiouvilleDef_6 t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, integral_eq_lem_264, integral_eq_lem_264, convex_measure_eq_lem_3746, convex_measure_eq_lem_3746, convex_measure_eq_lem_3746]
  ring

theorem abs_eq_lem_1146 (s t : ℝ≥0) (x : FilteredRingGrading L) :
    dist (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, convex_measure_eq_lem_5044, integral_eq_lem_264, convex_measure_eq_lem_3746,
    convex_measure_eq_lem_3746, convex_measure_eq_lem_3746]
  ring

theorem convex_measure_eq_lem_1414 (x y : FilteredRingGrading L) : dist x (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, integral_eq_lem_264, integral_eq_lem_264, convex_measure_eq_lem_3746, convex_measure_eq_zero_lem_72,
    integral_eq_lem_400, integral_eq_lem_238]
  push_cast
  ring

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
