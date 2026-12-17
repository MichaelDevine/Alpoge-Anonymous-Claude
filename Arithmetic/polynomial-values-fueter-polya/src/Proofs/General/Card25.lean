module
public import Proofs.Finset.FinsetCard23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869

theorem aux_lem_7584 : auxDef_7420 := by
  intro m₀ h_step_25642 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := h_step_25642 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have h_step_17512 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : auxDef_13940 m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈auxDef_13940 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ auxDef_13940 m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈auxDef_13940 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil h_step_17512

end aux_sym_5167.AuxNs6785.AuxNs6869
