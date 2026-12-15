module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14Part2

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [CoreArithmeticNs176 X]

theorem core_arithmetic_eq_lem_13206 (γ : ℝ≥0 → X) (s : ℝ≥0) : IsConvexMeasureLePred68 fun n => tendstoDef_14 γ n s := by
  intro x y t ht
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 x y (γ s) ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := ht.1
  have core_arithmetic_eq_lem_1284 : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [tendstoDef_14]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (polynomial_rings_eq_lem_2166 x y t)]
  nlinarith

theorem CoreArithmeticNs1718.core_arithmetic_eq_lem_12474 (h : CoreArithmeticNs1718 γ c) : IsConvexMeasureLePred68 (convexMeasureDef_398 γ) := by
  intro x y t ht
  have hl := ((h.tendsto_le_lem_4 x).const_mul (1 - t)).add ((h.tendsto_le_lem_4 y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.tendsto_le_lem_4 (polynomial_rings_eq_lem_2166 x y t))
    fun s => core_arithmetic_eq_lem_13206 γ s x y t ht

end CoreArithmeticNs176
end PlacedTensorLiouville
