module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CardLePred64

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332

theorem core_arithmetic_lt_lem_184 : IsCoreArithmeticEqPred1570 := by
  intro m₀ h_step_hyp_29006 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := h_step_hyp_29006 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have h_step_hyp_19782 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : coreArithmeticDef_2884 m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈coreArithmeticDef_2884 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ coreArithmeticDef_2884 m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈coreArithmeticDef_2884 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil h_step_hyp_19782

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
