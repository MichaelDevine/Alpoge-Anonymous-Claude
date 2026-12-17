module
public import Proofs.MvPolynomial.MvpolyIdealExp

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869

theorem aux_lem_21205 : auxDef_1958 := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have h_step_17512 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast h_step_17512

end aux_sym_5167.AuxNs6785.AuxNs6869
