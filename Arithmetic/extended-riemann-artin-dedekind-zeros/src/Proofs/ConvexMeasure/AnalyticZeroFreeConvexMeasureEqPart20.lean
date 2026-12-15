module
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1386

theorem convex_measure_eq_zero_lem_540 (A α : ℕ) (x : ℝ) : absDef_2 A α x ≤ 1 := min_le_left _ _

theorem convex_measure_eq_zero_lem_556 (A α : ℕ) : absDef_2 A α 0 = 0 := by
  unfold absDef_2
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurable_eq_lem_180 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => absDef_2 A α (φ μ) := by
  unfold absDef_2
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end ConvexMeasureNs1386
end AnalyticZeroFree
