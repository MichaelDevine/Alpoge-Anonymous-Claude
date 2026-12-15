module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DerivNormEventually

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs366
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime]

theorem log_le_lem_1536 {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) * g μ ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) ≤ B * Real.log p := by
  haveI := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  unfold primeIntegralPrimeDef
  calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) ∂zmodDef_38 p ≤ ∫ _μ, B ∂zmodDef_38 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
        by_cases h : μ ∈ matrix_linear_eq_lem_80 p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228, mul_comm]

theorem convex_measure_eq_lem_3534 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, f μ * g μ = f' μ * g' μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g') := by
  unfold primeIntegralPrimeDef
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem convex_measure_eq_of_measurable_lem_72 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) := by
  unfold primeIntegralPrimeDef
  rw [← integral_add (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 (Cone.measurable_sum_mem_lem hf hfb).1 (Cone.measurable_sum_mem_lem hh h_step_hyp_32836).1)
    (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 (Cone.measurable_sum_mem_lem hg hgb).1 (Cone.measurable_sum_mem_lem hh h_step_hyp_32836).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end AnalyticZeroFree.ConvexMeasureNs366
