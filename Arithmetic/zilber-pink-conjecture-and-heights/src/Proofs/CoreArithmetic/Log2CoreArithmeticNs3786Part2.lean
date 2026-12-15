module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Log2

def CoreArithmeticNs3786 (x n : ℕ) : Prop := x ≤ 2 ^ n
def CoreArithmeticNs3500 (x n : ℕ) : Prop := 2 ^ n ≤ x
def CoreArithmeticNs1346 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem CoreArithmeticNs1346.up (h : CoreArithmeticNs1346 x n) : CoreArithmeticNs3786 x n := by
  exact h.le
theorem CoreArithmeticNs1346.lo (h : CoreArithmeticNs1346 x n) : CoreArithmeticNs3500 x n := by
  exact h.ge

theorem core_arithmetic_le_lem_5160 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem core_arithmetic_le_lem_5768 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem CoreArithmeticNs3786.mono (hx : CoreArithmeticNs3786 x n) (h : n ≤ m) : CoreArithmeticNs3786 x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem CoreArithmeticNs3500.mono (hx : CoreArithmeticNs3500 x n) (h : m ≤ n) : CoreArithmeticNs3500 x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem CoreArithmeticNs3786.core_arithmetic_le_lem_78 (hy : CoreArithmeticNs3786 y n) (h : x ≤ y) : CoreArithmeticNs3786 x n := by
  exact h.trans hy
theorem CoreArithmeticNs3500.core_arithmetic_le_lem_78 (hx : CoreArithmeticNs3500 x n) (h : x ≤ y) : CoreArithmeticNs3500 y n := by
  exact hx.trans h

theorem CoreArithmeticNs3786.mvpoly_poly_eq_lem_20 : CoreArithmeticNs3786 0 0 := by
  exact Nat.zero_le _
theorem CoreArithmeticNs3786.mvpoly_poly_eq_lem : CoreArithmeticNs3786 1 0 := by
  exact le_rfl
theorem CoreArithmeticNs3786.IsCoreArithmeticEqPred2 : CoreArithmeticNs3786 2 1 := by
  exact le_rfl
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_126 (n : ℕ) : CoreArithmeticNs3786 (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 (n : ℕ) : CoreArithmeticNs3786 (2 ^ n) n := by
  exact le_rfl
theorem CoreArithmeticNs3786.add (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3786 y m) : CoreArithmeticNs3786 (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold CoreArithmeticNs3786 at *
  rw [pow_succ]
  omega
theorem CoreArithmeticNs3786.mul (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3786 y m) : CoreArithmeticNs3786 (x * y) (n + m) := by
  rw [CoreArithmeticNs3786, pow_add]
  exact Nat.mul_le_mul hx hy
theorem CoreArithmeticNs3786.pow (hx : CoreArithmeticNs3786 x n) (k : ℕ) : CoreArithmeticNs3786 (x ^ k) (k * n) := by
  rw [CoreArithmeticNs3786, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem CoreArithmeticNs3786.core_arithmetic_eq_lem_300 (hx : CoreArithmeticNs3786 x n) (hy : CoreArithmeticNs3500 y m) : CoreArithmeticNs3786 (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [CoreArithmeticNs3786]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem CoreArithmeticNs3786.log_le_lem_222 (hx : CoreArithmeticNs3786 x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem CoreArithmeticNs3786.matrixLinearDef_900 (hx : CoreArithmeticNs3786 x n) (hn : CoreArithmeticNs3786 (n + 1) m) : CoreArithmeticNs3786 (matrixLinearDef_900 x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.log_le_lem_222).trans hn
  rw [CoreArithmeticNs3786, PlacedTensorLiouville.PlaquetteModels.matrixLinearDef_900, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem CoreArithmeticNs3500.core_arithmetic_le_lem_112 (h : 1 ≤ x) : CoreArithmeticNs3500 x 0 := by
  exact h
theorem CoreArithmeticNs3500.nat_deg_exists_lem_2 (h : CoreArithmeticNs3500 x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 (n : ℕ) : CoreArithmeticNs3500 (2 ^ n) n := by
  exact le_rfl
theorem CoreArithmeticNs3500.mul (hx : CoreArithmeticNs3500 x n) (hy : CoreArithmeticNs3500 y m) : CoreArithmeticNs3500 (x * y) (n + m) := by
  rw [CoreArithmeticNs3500, pow_add]
  exact Nat.mul_le_mul hx hy
theorem CoreArithmeticNs3500.pow (hx : CoreArithmeticNs3500 x n) (k : ℕ) : CoreArithmeticNs3500 (x ^ k) (k * n) := by
  rw [CoreArithmeticNs3500, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem CoreArithmeticNs3500.core_arithmetic_eq_lem_300 (hx : CoreArithmeticNs3500 x n) (hy : CoreArithmeticNs3786 y m) (h0 : 0 < y) (h : m ≤ n) : CoreArithmeticNs3500 (x / y) (n - m) := by
  rw [CoreArithmeticNs3500, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem CoreArithmeticNs3500.matrixLinearDef_900 (x : ℕ) : CoreArithmeticNs3500 (matrixLinearDef_900 x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem core_arithmetic_eq_lem_108 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem core_arithmetic_eq_lem_40 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem abs_eq_lem_12 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "tac_step_24" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply CoreArithmeticNs1346.up; assumption) | exact CoreArithmeticNs3786.mvpoly_poly_eq_lem_20 | exact CoreArithmeticNs3786.mvpoly_poly_eq_lem | exact CoreArithmeticNs3786.IsCoreArithmeticEqPred2 | exact CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _
  | apply CoreArithmeticNs3786.add | apply CoreArithmeticNs3786.mul | exact CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _ | apply CoreArithmeticNs3786.pow | (apply CoreArithmeticNs3786.core_arithmetic_eq_lem_300; on_goal 2 => assumption))
macro "tac_step_32" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply CoreArithmeticNs1346.lo; assumption) | apply CoreArithmeticNs3500.mul | exact CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _ | apply CoreArithmeticNs3500.pow)

end PlacedTensorLiouville.PlaquetteModels.Log2
