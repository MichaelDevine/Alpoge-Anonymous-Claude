module
public import Proofs.General.AuxLemmas951

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5173

private theorem aux_le_lem_4551 {m : ℕ} (hm : 1 ≤ m) : (m + 2) ^ 6 ≤ aux_sym_7037.auxDef_9762 m := by
  unfold aux_sym_7037.auxDef_9762
  apply Nat.pow_le_pow_right (by omega)
  calc 6 ≤ 3 ^ 3 := by norm_num
    _ ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_7141 {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ aux_sym_7037.auxDef_9762 m := by
  calc n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (2 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ aux_sym_7037.auxDef_9762 m := aux_le_lem_4551 hm

theorem aux_le_lem_471 {m n c : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) (hc : c ≤ m) :
    c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
      2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c) ≤ aux_sym_7037.auxDef_9762 m := by
  calc c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c)
      ≤ m * (m * (2 * m + 4 * (m + 1) ^ 2 + m) + (m + 2 * (m * (2 * m + 4 * (m + 1) ^ 2 + m)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ aux_sym_7037.auxDef_9762 m := aux_le_lem_4551 hm

end AuxNs3019.AuxNs4389.AuxNs5173
