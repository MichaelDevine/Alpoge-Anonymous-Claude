import Proofs.General.AuxLemmas648

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_32703 : auxDef_3716 := by
  intro r x a j ha
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have hsq : a ^ 2 ^ (j + 1) = (a ^ 2 ^ j) ^ 2 := by
      rw [pow_succ, pow_mul]
    have aux_sym_10077 : r + 3 * (j + 1) = r + 3 * j + 3 := by omega
    rw [hsq, aux_sym_10077]
    calc (a ^ 2 ^ j) ^ 2 ≤ (ack (r + 3 * j) x + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_succ_of_le ih) 2
      _ ≤ ack (r + 3 * j + 3) x := ack_add_one_sq_lt_ack_add_three _ _

end aux_sym_5167.aux_sym_6953

