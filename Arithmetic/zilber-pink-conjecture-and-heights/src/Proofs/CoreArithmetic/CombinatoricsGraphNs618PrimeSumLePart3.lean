module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Real
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative

theorem prime_sum_le_lem_22 {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (h_coeff_eq_hyp_48 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : √x ≤ m) (hms : (m : ℝ) < √x + 1) (IsConvexMeasureExistsPred82 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integralDef_44 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have matrix_linear_mem_of_ideal_lem_42 := prime_abs_sum_le_lem_6 (κ := integralDef_44)
    (fun y₀ y₁ h₀ h₁ => abs_le_lem_888 h₀ h₁) hx0 hlo hhi IsConvexMeasureExistsPred82
  rw [prime_sum_mem_lem, prime_sum_mem_lem, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) matrix_linear_mem_of_ideal_lem_42
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨h_ne_zero_hyp_1144, h_step_hyp_27450⟩ := h_coeff_eq_hyp_48 p
  set A := integralDef_44 (x / p) / x
  set B := integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := integralDef_44 (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy h_ne_zero_hyp_1144
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right h_step_hyp_27450 hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end AnalyticZeroFree.Field.Quantitative
