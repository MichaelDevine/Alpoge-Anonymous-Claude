module

public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_le_lem_2782 (h_step_53332 : auxDef_6523) (h_step_27684 : auxDef_6201)
    {n : ℕ} (h0 : primeDef_187 n) (h1 : primeDef_187 (n + 1)) (h2 : primeDef_187 (n + 2)) :
    aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, aux_sym_5406, -, -⟩ := h_step_53332
  have h_step_3470 : aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ aux_sym_9553 n * aux_sym_9553 (n + 2) * aux_sym_9553 (n + 1) := by
    rw [one_mul]
    calc aux_sym_9553 (n * (n + 2) * (n + 1) ^ 2) ≤ aux_sym_9553 (n * (n + 2)) * aux_sym_9553 ((n + 1) ^ 2) := hmul _ _
      _ ≤ aux_sym_9553 n * aux_sym_9553 (n + 2) * aux_sym_9553 (n + 1) := by
        rw [aux_sym_5406 _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (aux_sym_9553 n * aux_sym_9553 (n + 2) * aux_sym_9553 (n + 1)) ^ 2 := Nat.pow_le_pow_left h_step_3470 2
    _ = aux_sym_9553 n ^ 2 * aux_sym_9553 (n + 2) ^ 2 * aux_sym_9553 (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (h_step_27684 2 n h0) (h_step_27684 2 _ h2)) (h_step_27684 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem aux_lem_29669 : auxDef_11610 := by
  intro h_step_53332 h_step_27684 K habc n h0 h1 h2
  have hR := aux_le_lem_2782 h_step_53332 h_step_27684 h0 h1 h2
  have h_step_8783 := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have h_step_2030 : ((n : ℝ) + 1) ^ 2 ≤
      K * (aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast h_step_8783
  have hcast : (aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := aux_sym_9553 (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have h_step_14946 : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have h_step_43288 : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := h_step_2030.trans (mul_le_mul_of_nonneg_left h_step_14946 hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) h_step_43288 4

end AuxNs3019
