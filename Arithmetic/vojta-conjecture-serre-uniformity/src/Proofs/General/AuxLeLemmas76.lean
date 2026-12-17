module
public import Proofs.General.AuxLemmas160

public section

namespace aux_sym_5167.AuxNs5494.AuxNs535
open aux_sym_4157

theorem aux_le_lem_6371 : ∀ (h y : ℕ), y ≤ aux_sym_8097 h y
  | 0, _ => le_rfl
  | h + 1, y => (aux_le_lem_6371 h y).trans Nat.lt_two_pow_self.le

theorem aux_le_lem_1455 : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → aux_sym_8097 h y ≤ aux_sym_8097 h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (aux_le_lem_1455 h hyz)

theorem aux_lt_lem_162 : ∀ (h y : ℕ), aux_sym_8097 h y < aux_sym_8097 h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (aux_lt_lem_162 h y)

theorem aux_eq_lem_6912 (k y : ℕ) : ∀ h, aux_sym_8097 h (aux_sym_8097 k y) = aux_sym_8097 (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (aux_eq_lem_6912 k y h)

theorem aux_le_lem_2391 (h y : ℕ) : 2 * aux_sym_8097 (h + 1) y ≤ aux_sym_8097 (h + 1) (y + 1) := by
  change 2 * 2 ^ aux_sym_8097 h y ≤ 2 ^ aux_sym_8097 h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (aux_lt_lem_162 h y)

theorem aux_le_lem_4698 (h y : ℕ) : aux_sym_8097 (h + 2) y * aux_sym_8097 (h + 2) y ≤ aux_sym_8097 (h + 2) (y + 1) := by
  change 2 ^ aux_sym_8097 (h + 1) y * 2 ^ aux_sym_8097 (h + 1) y ≤ 2 ^ aux_sym_8097 (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (aux_le_lem_2391 h y)

variable {h h' y y' z a b n : ℕ}

theorem aux_le_lem_8338 (hn : n ≤ y) : n ≤ aux_sym_8097 h y := hn.trans (aux_le_lem_6371 h y)

theorem aux_le_lem_7227 (ha : a ≤ aux_sym_8097 h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ aux_sym_8097 h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (aux_le_lem_1455 h hyz)).trans ?_
  rw [Nat.add_comm, ← aux_eq_lem_6912]
  exact aux_le_lem_6371 k _

theorem aux_le_lem_7339 (ha : a ≤ aux_sym_8097 h y) (hyz : y + 1 ≤ z) : a + 1 ≤ aux_sym_8097 h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (aux_lt_lem_162 h y))).trans (aux_le_lem_1455 h hyz)

theorem aux_le_lem_5650 (ha : a ≤ aux_sym_8097 (h + 1) y) (hb : b ≤ aux_sym_8097 (h + 1) y') (hyz : y + 1 ≤ z)
    (h_step_21101 : y' + 1 ≤ z) : a + b ≤ aux_sym_8097 (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (aux_le_lem_1455 (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (aux_le_lem_1455 (h + 1) (show y' ≤ w by omega))
  have := aux_le_lem_2391 h w
  omega

theorem aux_le_lem_4157 (ha : a ≤ aux_sym_8097 (h + 2) y) (hb : b ≤ aux_sym_8097 (h + 2) y') (hyz : y + 1 ≤ z)
    (h_step_21101 : y' + 1 ≤ z) : a * b ≤ aux_sym_8097 (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (aux_le_lem_1455 (h + 2) (show y ≤ w by omega)))
    (hb.trans (aux_le_lem_1455 (h + 2) (show y' ≤ w by omega)))).trans (aux_le_lem_4698 h w)

theorem aux_le_lem_7991 (ha : a ≤ aux_sym_8097 h y) : 2 ^ a ≤ aux_sym_8097 (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end aux_sym_5167.AuxNs5494.AuxNs535
