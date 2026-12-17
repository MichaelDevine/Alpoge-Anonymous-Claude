module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_28798 : auxDef_5325 := by
  intro hprim ε K _ hK a b y ha hb hab hy
  have h_step_3470 : (aux_sym_9553 (a * b * (a + b)) : ℝ) ≤ (4 : ℝ) ^ y := by
    exact_mod_cast hprim _ y (by positivity) hy
  have hc := hK a b (a + b) ha hb hab rfl
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    linarith
  calc ((a + b : ℕ) : ℝ) ≤ K * (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ (1 + ε) := hc
    _ ≤ K * ((4 : ℝ) ^ y) ^ (1 + ε) := by gcongr
    _ = K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end AuxNs3019
