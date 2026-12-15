module
public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

def IsConvexMeasureLePred134 (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem convex_measure_le_lem_3628 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ IsConvexMeasureLePred134 η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem convex_measure_le_lem_2146 {η : ℝ} (hη : 0 < η) (x : ℝ) : IsConvexMeasureLePred134 η x ≤ 1 / 2 := by
  unfold IsConvexMeasureLePred134
  rw [div_le_iff₀ hη]
  have h1 := min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2)
  have h2 := min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)
  apply max_le <;> linarith

theorem convex_measure_eq_zero_lem_290 {η x : ℝ} (h : x ≤ 1 - η / 4 ∨ 1 + η / 2 ≤ x) : IsConvexMeasureLePred134 η x = 0 := by
  unfold IsConvexMeasureLePred134
  have : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_right this, zero_div]

theorem convex_measure_eq_lem_1258 {η l : ℝ} (hη : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (MatrixLinearNs370.IsSuppAbsLePred η l μ : ℝ) = η * l * IsConvexMeasureLePred134 η (μ / l) := by
  unfold MatrixLinearNs370.IsSuppAbsLePred IsConvexMeasureLePred134 MatrixLinearNs370.polynomial_rings_prop_lem_12 MatrixLinearNs370.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have matrix_linear_eq_lem_9940 : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [matrix_linear_eq_lem_9940]
  field_simp

theorem convex_measure_subset_lem_30 {η l : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) :
    MatrixLinearNs370.coreArithmeticDef_804 η l ⊆ Set.Icc (l / 2) (2 * l) := by
  intro μ hμ
  simp only [MatrixLinearNs370.coreArithmeticDef_804, MatrixLinearNs370.lo, MatrixLinearNs370.polynomial_rings_prop_lem_12, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

end AnalyticZeroFree
