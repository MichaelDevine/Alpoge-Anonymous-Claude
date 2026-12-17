module
public import Proofs.Topology.ZmodFilterLog5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs376

def aux_sym_10408 (x n : ℕ) : Prop := x ≤ 2 ^ n
def aux_sym_9554 (x n : ℕ) : Prop := 2 ^ n ≤ x
def AuxNs2362 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem AuxNs2362.up (h : AuxNs2362 x n) : aux_sym_10408 x n := by
  exact h.le
theorem AuxNs2362.lo (h : AuxNs2362 x n) : aux_sym_9554 x n := by
  exact h.ge

theorem aux_sym_8340 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem aux_sym_9393 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem aux_sym_10408.mono (hx : aux_sym_10408 x n) (h : n ≤ m) : aux_sym_10408 x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem aux_sym_9554.mono (hx : aux_sym_9554 x n) (h : m ≤ n) : aux_sym_9554 x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem aux_sym_10408.aux_sym_224 (hy : aux_sym_10408 y n) (h : x ≤ y) : aux_sym_10408 x n := by
  exact h.trans hy
theorem aux_sym_9554.aux_sym_224 (hx : aux_sym_9554 x n) (h : x ≤ y) : aux_sym_9554 y n := by
  exact hx.trans h

theorem aux_sym_10408.aux_sym_256 : aux_sym_10408 0 0 := by
  exact Nat.zero_le _
theorem aux_sym_10408.aux_sym_62 : aux_sym_10408 1 0 := by
  exact le_rfl
theorem aux_sym_10408.aux_sym_105 : aux_sym_10408 2 1 := by
  exact le_rfl
theorem aux_sym_10408.aux_lem_283 (n : ℕ) : aux_sym_10408 (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem aux_sym_10408.aux_lem_16339 (n : ℕ) : aux_sym_10408 (2 ^ n) n := by
  exact le_rfl
theorem aux_sym_10408.add (hx : aux_sym_10408 x n) (hy : aux_sym_10408 y m) : aux_sym_10408 (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold aux_sym_10408 at *
  rw [pow_succ]
  omega
theorem aux_sym_10408.mul (hx : aux_sym_10408 x n) (hy : aux_sym_10408 y m) : aux_sym_10408 (x * y) (n + m) := by
  rw [aux_sym_10408, pow_add]
  exact Nat.mul_le_mul hx hy
theorem aux_sym_10408.pow (hx : aux_sym_10408 x n) (k : ℕ) : aux_sym_10408 (x ^ k) (k * n) := by
  rw [aux_sym_10408, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem aux_sym_10408.aux_decl_448 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) : aux_sym_10408 (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [aux_sym_10408]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem aux_sym_10408.aux_sym_1586 (hx : aux_sym_10408 x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem aux_sym_10408.aux_sym_6360 (hx : aux_sym_10408 x n) (hn : aux_sym_10408 (n + 1) m) : aux_sym_10408 (aux_sym_6360 x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.aux_sym_1586).trans hn
  rw [aux_sym_10408, aux_sym_4249.AuxNs385.aux_sym_6360, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem aux_sym_9554.aux_lem_583 (h : 1 ≤ x) : aux_sym_9554 x 0 := by
  exact h
theorem aux_sym_9554.aux_sym_233 (h : aux_sym_9554 x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem aux_sym_9554.aux_lem_16339 (n : ℕ) : aux_sym_9554 (2 ^ n) n := by
  exact le_rfl
theorem aux_sym_9554.mul (hx : aux_sym_9554 x n) (hy : aux_sym_9554 y m) : aux_sym_9554 (x * y) (n + m) := by
  rw [aux_sym_9554, pow_add]
  exact Nat.mul_le_mul hx hy
theorem aux_sym_9554.pow (hx : aux_sym_9554 x n) (k : ℕ) : aux_sym_9554 (x ^ k) (k * n) := by
  rw [aux_sym_9554, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem aux_sym_9554.aux_decl_448 (hx : aux_sym_9554 x n) (hy : aux_sym_10408 y m) (h0 : 0 < y) (h : m ≤ n) : aux_sym_9554 (x / y) (n - m) := by
  rw [aux_sym_9554, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem aux_sym_9554.aux_sym_6360 (x : ℕ) : aux_sym_9554 (aux_sym_6360 x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem aux_eq_lem_106 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem aux_eq_lem_38 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem aux_eq_lem_112 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "w606267" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply AuxNs2362.up; assumption) | exact aux_sym_10408.aux_sym_256 | exact aux_sym_10408.aux_sym_62 | exact aux_sym_10408.aux_sym_105 | exact aux_sym_10408.aux_lem_283 _
  | apply aux_sym_10408.add | apply aux_sym_10408.mul | exact aux_sym_10408.aux_lem_16339 _ | apply aux_sym_10408.pow | (apply aux_sym_10408.aux_decl_448; on_goal 2 => assumption))
macro "w864160" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply AuxNs2362.lo; assumption) | apply aux_sym_9554.mul | exact aux_sym_9554.aux_lem_16339 _ | apply aux_sym_9554.pow)

end aux_sym_4249.AuxNs385.AuxNs376
