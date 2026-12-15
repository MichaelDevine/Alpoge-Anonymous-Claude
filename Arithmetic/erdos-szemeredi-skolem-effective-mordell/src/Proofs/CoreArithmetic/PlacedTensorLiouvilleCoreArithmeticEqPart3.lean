module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14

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
  have cn := convex_measure_le_lem_3406 x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [tendstoDef_14, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem CoreArithmeticNs1718.core_arithmetic_eq_lem_12474 (h : CoreArithmeticNs1718 γ c) : IsConvexMeasureLePred68 (convexMeasureDef_398 γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_le_lem_4 x).const_mul _).add ((h.tendsto_le_lem_4 y).const_mul _))
    (h.tendsto_le_lem_4 _) fun s => core_arithmetic_eq_lem_13206 γ s x y t ht

end CoreArithmeticNs176
end PlacedTensorLiouville
