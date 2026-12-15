import Mathlib

namespace ProjectiveVarieties.L.CoreArithmeticNs20
variable {x a b e f : ℕ}

theorem core_arithmetic_le_lem (h : 2 ≤ x) (c : ℕ) : c ≤ x ^ c := (Nat.lt_pow_self h).le

theorem core_arithmetic_le_lem_90 (p : a ≤ x ^ e) (q : b ≤ x ^ f) : a * b ≤ x ^ (e + f) := pow_add x e f ▸ Nat.mul_le_mul p q

theorem tensorPower (p : a ≤ x ^ e) (k : ℕ) : a ^ k ≤ x ^ (e * k) := pow_mul x e k ▸ Nat.pow_le_pow_left p k

theorem ad (h : 2 ≤ x) (p : a ≤ x ^ e) (q : b ≤ x ^ f) : a + b ≤ x ^ (e + f + 1) := by
  have u := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right e f))
  have v := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left f e))
  rw [pow_succ]
  nlinarith

theorem core_arithmetic_le_lem_14 (r : ℕ) : r ≤ (2 * r) ^ 1 := by rw [pow_one]; omega

end ProjectiveVarieties.L.CoreArithmeticNs20
