module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegral34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs914IntegralLeMeasurablePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
theorem convex_measure_eq_zero_lem_1020 (x : FilteredRingGrading L) : integralDef_40 x x = 0 := ConvexMeasureNs914.convex_measure_eq_zero_lem_1020 x
theorem convex_measure_le_lem_1688 (x y : FilteredRingGrading L) : integralDef_40 x y = integralDef_40 y x := by
  simp only [integralDef_40, add_comm]
theorem convex_measure_eq_zero_lem_124 (x y z : FilteredRingGrading L) : integralDef_40 x z ≤ integralDef_40 x y + integralDef_40 y z :=
  ConvexMeasureNs914.convex_measure_eq_zero_lem_124 x y z
theorem convex_measure_eq_lem_7302 {x y : FilteredRingGrading L} (h : integralDef_40 x y = 0) : x = y := ConvexMeasureNs914.convex_measure_eq_lem_7302 h
instance : MetricSpace (FilteredRingGrading L) where
  dist := integralDef_40
  dist_self := convex_measure_eq_zero_lem_1020
  dist_comm := convex_measure_le_lem_1688
  dist_triangle := convex_measure_eq_zero_lem_124
  eq_of_dist_eq_zero := convex_measure_eq_lem_7302
theorem integral_eq_lem_128 (x y : FilteredRingGrading L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r)) := rfl
theorem integral_eq_lem_174 (x y : FilteredRingGrading L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y := integral_eq_lem_296 x y
theorem integrable_integral_le_lem_10 (x y : FilteredRingGrading L) : Integrable (fun a => ConvexMeasureNs2062.convexMeasureDef_34 (x.step a) (y.step a)) ∧
    ∫ a, ConvexMeasureNs2062.convexMeasureDef_34 (x.step a) (y.step a) ≤ √(mass_2 L) * dist x y :=
  ⟨ConvexMeasureNs914.integrable_eq_lem_142 x y, ConvexMeasureNs914.integrable_integral_le_lem_10 x y⟩
theorem convex_measure_exists_lem_60 (x : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) : ∃ y : FilteredRingGrading L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  ConvexMeasureNs914.convex_measure_exists_lem_60 x hε
theorem abs_eq_lem_1412 : Dense {x : FilteredRingGrading L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := convex_measure_exists_lem_60 x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem matrix_exists_of_lin_indep_lem : CompleteSpace (FilteredRingGrading L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := ConvexMeasureNs914.tendsto_exists_lem_44 u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem tendsto_eq_lem_116 {x : ℕ → FilteredRingGrading L} {y : FilteredRingGrading L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ConvexMeasureNs2062.convexMeasureDef_34 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  ConvexMeasureNs914.tendsto_eq_lem_116 (tendsto_iff_dist_tendsto_zero.1 h)
end FilteredRingGrading

end PlacedTensorLiouville
