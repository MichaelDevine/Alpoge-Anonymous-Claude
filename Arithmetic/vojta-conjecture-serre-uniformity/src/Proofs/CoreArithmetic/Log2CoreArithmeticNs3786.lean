module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Log2

def CoreArithmeticNs3786 (x n : ℕ) : Prop := x ≤ 2 ^ n
def CoreArithmeticNs3500 (x n : ℕ) : Prop := 2 ^ n ≤ x
def CoreArithmeticNs1346 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem CoreArithmeticNs1346.up (h : CoreArithmeticNs1346 x n) : CoreArithmeticNs3786 x n := le_of_eq h
theorem CoreArithmeticNs1346.lo (h : CoreArithmeticNs1346 x n) : CoreArithmeticNs3500 x n := ge_of_eq h

theorem core_arithmetic_le_lem_5160 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem core_arithmetic_le_lem_5768 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem CoreArithmeticNs3786.mono (hx : CoreArithmeticNs3786 x n) (h : n ≤ m) : CoreArithmeticNs3786 x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem CoreArithmeticNs3500.mono (hx : CoreArithmeticNs3500 x n) (h : m ≤ n) : CoreArithmeticNs3500 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem CoreArithmeticNs3786.core_arithmetic_le_lem_78 (hy : CoreArithmeticNs3786 y n) (h : x ≤ y) : CoreArithmeticNs3786 x n := h.trans hy
theorem CoreArithmeticNs3500.core_arithmetic_le_lem_78 (hx : CoreArithmeticNs3500 x n) (h : x ≤ y) : CoreArithmeticNs3500 y n := hx.trans h

theorem CoreArithmeticNs3786.mvpoly_poly_eq_lem_20 : CoreArithmeticNs3786 0 0 := Nat.zero_le _
theorem CoreArithmeticNs3786.mvpoly_poly_eq_lem : CoreArithmeticNs3786 1 0 := le_rfl
theorem CoreArithmeticNs3786.IsCoreArithmeticEqPred2 : CoreArithmeticNs3786 2 1 := le_rfl
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_126 (n : ℕ) : CoreArithmeticNs3786 (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 (n : ℕ) : CoreArithmeticNs3786 (2 ^ n) n := le_rfl
theorem CoreArithmeticNs3786.add (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3786 y m) : CoreArithmeticNs3786 (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold CoreArithmeticNs3786 at *
  omega
theorem CoreArithmeticNs3786.mul (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3786 y m) : CoreArithmeticNs3786 (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem CoreArithmeticNs3786.pow (hx : CoreArithmeticNs3786 x n) (k : ℕ) : CoreArithmeticNs3786 (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_300 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) : CoreArithmeticNs3786 (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem CoreArithmeticNs3786.log_le_lem_222 (hx : CoreArithmeticNs3786 x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem CoreArithmeticNs3786.matrixLinearDef_900 (hx : CoreArithmeticNs3786 x n) (hn : CoreArithmeticNs3786 (n + 1) m) : CoreArithmeticNs3786 (matrixLinearDef_900 x) (3 * m) :=
  (hn.core_arithmetic_le_lem_78 (Nat.succ_le_succ hx.log_le_lem_222)).pow 3

theorem CoreArithmeticNs3500.core_arithmetic_le_lem_112 (h : 1 ≤ x) : CoreArithmeticNs3500 x 0 := h
theorem CoreArithmeticNs3500.nat_deg_exists_lem_2 (h : CoreArithmeticNs3500 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 (n : ℕ) : CoreArithmeticNs3500 (2 ^ n) n := le_rfl
theorem CoreArithmeticNs3500.mul (hx : CoreArithmeticNs3500 x n) (hy : CoreArithmeticNs3500 y m) : CoreArithmeticNs3500 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem CoreArithmeticNs3500.pow (hx : CoreArithmeticNs3500 x n) (k : ℕ) : CoreArithmeticNs3500 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem CoreArithmeticNs3500.core_arithmetic_eq_lem_300 (hx : CoreArithmeticNs3500 x n) (hy : CoreArithmeticNs3786 y m) (h0 : 0 < y) (h : m ≤ n) : CoreArithmeticNs3500 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem CoreArithmeticNs3500.matrixLinearDef_900 (x : ℕ) : CoreArithmeticNs3500 (matrixLinearDef_900 x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem core_arithmetic_eq_lem_108 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem core_arithmetic_eq_lem_40 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem abs_eq_lem_12 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "tac_step_24" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply CoreArithmeticNs1346.up; assumption) | exact CoreArithmeticNs3786.mvpoly_poly_eq_lem_20 | exact CoreArithmeticNs3786.mvpoly_poly_eq_lem | exact CoreArithmeticNs3786.IsCoreArithmeticEqPred2 | exact CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _
  | apply CoreArithmeticNs3786.add | apply CoreArithmeticNs3786.mul | exact CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _ | apply CoreArithmeticNs3786.pow | (apply CoreArithmeticNs3786.core_arithmetic_eq_lem_300; on_goal 2 => assumption))
macro "tac_step_32" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply CoreArithmeticNs1346.lo; assumption) | apply CoreArithmeticNs3500.mul | exact CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _ | apply CoreArithmeticNs3500.pow)

end PlacedTensorLiouville.PlaquetteModels.Log2
