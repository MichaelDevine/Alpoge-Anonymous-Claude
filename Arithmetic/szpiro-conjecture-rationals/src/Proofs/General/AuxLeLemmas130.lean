module

public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157 Real

private theorem aux_le_lem_7205 {c M : ℝ} (hc : 0 < c)
    (h : c ≤ M * c ^ ((6 : ℝ) / 7)) : c ≤ M ^ 7 := by
  have hsplit : c = c ^ ((1 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) := by
    rw [← rpow_add hc]; norm_num
  have aux_sym_5102 : c ^ ((1 : ℝ) / 7) ≤ M := by
    nth_rw 1 [hsplit] at h
    exact le_of_mul_le_mul_right h (rpow_pos_of_pos hc _)
  calc c = (c ^ ((1 : ℝ) / 7)) ^ 7 := by
        rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
    _ ≤ M ^ 7 := pow_le_pow_left₀ (rpow_nonneg hc.le _) aux_sym_5102 7

theorem aux_lem_18511 : auxDef_7480 := by
  intro K hK L hL a b ha hb hab h_step_3470
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have habc := hK 34 a b (a + b) ha hb hab rfl
  rw [show (1 : ℝ) + 1 / ((34 : ℕ) + 1 : ℝ) = 36 / 35 by norm_num] at habc
  have h_step_14704 : 0 ≤ L := zero_le_one.trans hL
  have h_step_17129 : (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) ≤
      L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
    calc (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35)
        ≤ (L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) ^ ((36 : ℝ) / 35) :=
          rpow_le_rpow (Nat.cast_nonneg _) h_step_3470 (by norm_num)
      _ = L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
          rw [mul_rpow h_step_14704 (rpow_nonneg hc.le _), ← rpow_mul hc.le]; norm_num
  have h_step_7688 : ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := by
    refine aux_le_lem_7205 hc ?_
    calc ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) * (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) := habc
      _ ≤ (K 34 : ℝ) * (L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left h_step_17129 (Nat.cast_nonneg _)
      _ = (K 34 : ℝ) * L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by ring
  calc ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := h_step_7688
    _ = (K 34 : ℝ) ^ 7 * L ^ ((36 : ℝ) / 5) := by
        rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul h_step_14704]; norm_num
    _ ≤ (K 34 : ℝ) ^ 7 * L ^ 8 := by
        gcongr
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hL (by norm_num)

end AuxNs3019.AuxNs2509
