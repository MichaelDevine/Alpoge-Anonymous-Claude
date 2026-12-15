module
public import Proofs.CoreArithmetic.AbcStatementTower

public section

namespace Arithmetic2.PolynomialRingsNs1842.CoreArithmeticNs288
open AbcStatement

theorem log_abs_le_lem_124 : ∀ (h y : ℕ), y ≤ tower h y
  | 0, _ => le_rfl
  | h + 1, y => (log_abs_le_lem_124 h y).trans Nat.lt_two_pow_self.le

theorem abs_eq_lem_236 : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → tower h y ≤ tower h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (abs_eq_lem_236 h hyz)

theorem core_arithmetic_le_of_abs_lem_8 : ∀ (h y : ℕ), tower h y < tower h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (core_arithmetic_le_of_abs_lem_8 h y)

theorem core_arithmetic_le_of_abs_lem_36 (k y : ℕ) : ∀ h, tower h (tower k y) = tower (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (core_arithmetic_le_of_abs_lem_36 k y h)

theorem core_arithmetic_le_lem_1638 (h y : ℕ) : 2 * tower (h + 1) y ≤ tower (h + 1) (y + 1) := by
  change 2 * 2 ^ tower h y ≤ 2 ^ tower h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_of_abs_lem_8 h y)

theorem core_arithmetic_le_lem_3074 (h y : ℕ) : tower (h + 2) y * tower (h + 2) y ≤ tower (h + 2) (y + 1) := by
  change 2 ^ tower (h + 1) y * 2 ^ tower (h + 1) y ≤ 2 ^ tower (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_1638 h y)

variable {h h' y y' z a b n : ℕ}

theorem core_arithmetic_le_lem_5356 (hn : n ≤ y) : n ≤ tower h y := hn.trans (log_abs_le_lem_124 h y)

theorem core_arithmetic_le_lem_4664 (ha : a ≤ tower h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ tower h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (abs_eq_lem_236 h hyz)).trans ?_
  rw [Nat.add_comm, ← core_arithmetic_le_of_abs_lem_36]
  exact log_abs_le_lem_124 k _

theorem core_arithmetic_le_lem_4742 (ha : a ≤ tower h y) (hyz : y + 1 ≤ z) : a + 1 ≤ tower h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (core_arithmetic_le_of_abs_lem_8 h y))).trans (abs_eq_lem_236 h hyz)

theorem core_arithmetic_le_lem_3702 (ha : a ≤ tower (h + 1) y) (hb : b ≤ tower (h + 1) y') (hyz : y + 1 ≤ z)
    (h_ne_hyp_168 : y' + 1 ≤ z) : a + b ≤ tower (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (abs_eq_lem_236 (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (abs_eq_lem_236 (h + 1) (show y' ≤ w by omega))
  have := core_arithmetic_le_lem_1638 h w
  omega

theorem core_arithmetic_le_lem_2742 (ha : a ≤ tower (h + 2) y) (hb : b ≤ tower (h + 2) y') (hyz : y + 1 ≤ z)
    (h_ne_hyp_168 : y' + 1 ≤ z) : a * b ≤ tower (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (abs_eq_lem_236 (h + 2) (show y ≤ w by omega)))
    (hb.trans (abs_eq_lem_236 (h + 2) (show y' ≤ w by omega)))).trans (core_arithmetic_le_lem_3074 h w)

theorem core_arithmetic_le_lem_5130 (ha : a ≤ tower h y) : 2 ^ a ≤ tower (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end Arithmetic2.PolynomialRingsNs1842.CoreArithmeticNs288
