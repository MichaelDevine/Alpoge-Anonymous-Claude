import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.General.AuxLeLemmas27

namespace aux_sym_5167.E.AuxStruct286
open aux_sym_5167.E

theorem aux_le_lem_1113 (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem aux_le_lem_4523 (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (aux_le_lem_1113 m) k

theorem aux_le_lem_2696 (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (aux_le_lem_4523 m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_eq_lem_8 (m : ℕ) : Real.log (aux_decl_982 m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [aux_decl_982, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem aux_sym_10003 : logDef_13 := by
  intro n m J hnm aux_sym_5952
  have hP : (0 : ℝ) < (aux_decl_982 m : ℝ) := by
    have : 0 < aux_decl_982 m := by unfold aux_decl_982; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (aux_sym_5167.E.AuxNs1686.aux_lem_2993 n m hnm)).trans aux_sym_5952, ?_, ?_⟩
  · have aux_sym_5417 : Real.log (aux_decl_982 m : ℝ) ≤ Real.log J := Real.log_le_log hP aux_sym_5952
    rw [log_eq_lem_8] at aux_sym_5417
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast aux_le_lem_2696 m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_step_37854 : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have h_step_54353 : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR h_step_37854 aux_sym_5417
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR h_step_54353 ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl h_step_37854
      _ ≤ Real.log J := aux_sym_5417
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold aux_decl_982
    exact (aux_le_lem_4523 m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem aux_lem_21745 : auxDef_9821 := fun _ => aux_sym_10003

end aux_sym_5167.E.AuxStruct286
