module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs138
open CoreArithmeticNs176

theorem core_arithmetic_eq_lem_12316 {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = polynomial_rings_eq_lem_2166 x y t := by
  obtain ⟨h0, h1⟩ := ht
  have hx := h x
  have hy := h y
  simp only [dist_self, dist_comm y] at hx hy
  exact convex_measure_eq_lem_4812 ⟨h0, h1⟩
    ((sq_le_sq₀ dist_nonneg (mul_nonneg h0 dist_nonneg)).1 (by linear_combination hx))
    ((sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).1 (by linear_combination hy))

end PlacedTensorLiouville.TensorLiouvilleNs138
