module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs3530

theorem polynomial_rings_le_lem {x h C E Θ S P q : ℝ} {n M : ℕ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hC : 0 ≤ C) (hS0 : 0 ≤ S)
    (hS : S ≤ M * (5 * x)) (h_le_hyp_6798 : (M : ℝ) ≤ P) (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ x ^ 2) (h_step_hyp_4904 : 0 ≤ E)
    (hE : E ≤ (n : ℝ) ^ 3) (hnx : (n : ℝ) ≤ x) (h_eq_hyp_6460 : 5 + 2 * C ≤ x) (h_step_hyp_51752 : P * x ^ 4 ≤ Θ) :
    h * S * q + C * h * M * (E + n ^ 2) ≤ h * Θ := by
  have hx0 : 0 ≤ x := by linarith
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hx hx2]
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hnx 2
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hnx 3
  have h1 : S * q ≤ (M * (5 * x)) * x ^ 2 := mul_le_mul hS hq polynomial_rings_eq_lem_1442 (by positivity)
  have h2 : E + (n : ℝ) ^ 2 ≤ 2 * x ^ 3 := by linarith
  have h3 : C * M * (E + (n : ℝ) ^ 2) ≤ C * M * (2 * x ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hC prop_fld_1538)
  have h4 : (M : ℝ) * x ^ 3 * (5 + 2 * C) ≤ M * x ^ 3 * x :=
    mul_le_mul_of_nonneg_left h_eq_hyp_6460 (by positivity)
  have h5 : (M : ℝ) * x ^ 4 ≤ P * x ^ 4 := mul_le_mul_of_nonneg_right h_le_hyp_6798 (by positivity)
  have e1 : (M : ℝ) * (5 * x) * x ^ 2 + C * M * (2 * x ^ 3) = M * x ^ 3 * (5 + 2 * C) := by ring
  have e2 : (M : ℝ) * x ^ 3 * x = M * x ^ 4 := by ring
  have key : S * q + C * M * (E + (n : ℝ) ^ 2) ≤ Θ := by linarith
  calc h * S * q + C * h * M * (E + (n : ℝ) ^ 2) = h * (S * q + C * M * (E + (n : ℝ) ^ 2)) := by ring
    _ ≤ h * Θ := mul_le_mul_of_nonneg_left key hh

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs3530
