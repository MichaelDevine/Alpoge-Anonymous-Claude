module

public import Proofs.Topology.ZmodFilterLog

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs376

def aux_sym_10408 (x n : ℕ) : Prop := x ≤ 2 ^ n
def aux_sym_9554 (x n : ℕ) : Prop := 2 ^ n ≤ x
def AuxNs2362 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem AuxNs2362.up (h : AuxNs2362 x n) : aux_sym_10408 x n := le_of_eq h
theorem AuxNs2362.lo (h : AuxNs2362 x n) : aux_sym_9554 x n := ge_of_eq h

theorem aux_sym_8340 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem aux_sym_9393 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem aux_sym_10408.mono (hx : aux_sym_10408 x n) (h : n ≤ m) : aux_sym_10408 x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem aux_sym_9554.mono (hx : aux_sym_9554 x n) (h : m ≤ n) : aux_sym_9554 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem aux_sym_10408.aux_sym_224 (hy : aux_sym_10408 y n) (h : x ≤ y) : aux_sym_10408 x n := h.trans hy
theorem aux_sym_9554.aux_sym_224 (hx : aux_sym_9554 x n) (h : x ≤ y) : aux_sym_9554 y n := hx.trans h

theorem aux_sym_10408.aux_sym_256 : aux_sym_10408 0 0 := Nat.zero_le _
theorem aux_sym_10408.aux_sym_62 : aux_sym_10408 1 0 := le_rfl
theorem aux_sym_10408.aux_sym_105 : aux_sym_10408 2 1 := le_rfl
theorem aux_sym_10408.aux_lem_283 (n : ℕ) : aux_sym_10408 (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem aux_sym_10408.aux_lem_16339 (n : ℕ) : aux_sym_10408 (2 ^ n) n := le_rfl
theorem aux_sym_10408.add (hx : aux_sym_10408 x n) (hy : aux_sym_10408 y m) : aux_sym_10408 (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold aux_sym_10408 at *
  omega
theorem aux_sym_10408.mul (hx : aux_sym_10408 x n) (hy : aux_sym_10408 y m) : aux_sym_10408 (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem aux_sym_10408.pow (hx : aux_sym_10408 x n) (k : ℕ) : aux_sym_10408 (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem aux_sym_10408.aux_decl_448 (hx : aux_sym_10408 x n) (hy : aux_sym_9554 y m) : aux_sym_10408 (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem aux_sym_10408.aux_sym_1586 (hx : aux_sym_10408 x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem aux_sym_10408.aux_sym_6360 (hx : aux_sym_10408 x n) (hn : aux_sym_10408 (n + 1) m) : aux_sym_10408 (aux_sym_6360 x) (3 * m) :=
  (hn.aux_sym_224 (Nat.succ_le_succ hx.aux_sym_1586)).pow 3

theorem aux_sym_9554.aux_lem_583 (h : 1 ≤ x) : aux_sym_9554 x 0 := h
theorem aux_sym_9554.aux_sym_233 (h : aux_sym_9554 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem aux_sym_9554.aux_lem_16339 (n : ℕ) : aux_sym_9554 (2 ^ n) n := le_rfl
theorem aux_sym_9554.mul (hx : aux_sym_9554 x n) (hy : aux_sym_9554 y m) : aux_sym_9554 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem aux_sym_9554.pow (hx : aux_sym_9554 x n) (k : ℕ) : aux_sym_9554 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem aux_sym_9554.aux_decl_448 (hx : aux_sym_9554 x n) (hy : aux_sym_10408 y m) (h0 : 0 < y) (h : m ≤ n) : aux_sym_9554 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem aux_sym_9554.aux_sym_6360 (x : ℕ) : aux_sym_9554 (aux_sym_6360 x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem aux_eq_lem_106 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem aux_eq_lem_38 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem aux_eq_lem_112 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "w606267" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply AuxNs2362.up; assumption) | exact aux_sym_10408.aux_sym_256 | exact aux_sym_10408.aux_sym_62 | exact aux_sym_10408.aux_sym_105 | exact aux_sym_10408.aux_lem_283 _
  | apply aux_sym_10408.add | apply aux_sym_10408.mul | exact aux_sym_10408.aux_lem_16339 _ | apply aux_sym_10408.pow | (apply aux_sym_10408.aux_decl_448; on_goal 2 => assumption))
macro "w864160" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply AuxNs2362.lo; assumption) | apply aux_sym_9554.mul | exact aux_sym_9554.aux_lem_16339 _ | apply aux_sym_9554.pow)

end aux_sym_4249.AuxNs385.AuxNs376
