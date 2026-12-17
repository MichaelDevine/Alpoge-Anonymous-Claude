import Proofs.Finset.ExpFinsetCard3
set_option autoImplicit false

namespace AuxNs3482.Q
def aux_sym_8248 (k x : ℕ) : ℕ := x ^ 2 ^ k
def aux_sym_6058 (R : ℕ) : Prop := 65536 ≤ R
theorem aux_eq_lem_13993 (k x : ℕ) : aux_sym_8248 (k + 1) x = aux_sym_8248 k x * aux_sym_8248 k x := by rw [aux_sym_8248, aux_sym_8248, pow_succ, pow_mul, sq]
theorem aux_eq_lem_8616 (a b x : ℕ) : aux_sym_8248 a (aux_sym_8248 b x) = aux_sym_8248 (a + b) x := by rw [aux_sym_8248, aux_sym_8248, aux_sym_8248, ← pow_mul, ← pow_add, add_comm]
theorem aux_le_lem_2757 {a b : ℕ} (h : a ≤ b) (x : ℕ) : aux_sym_8248 a x ≤ aux_sym_8248 b x :=
  monotone_nat_of_le_succ (f := fun k => aux_sym_8248 k x) (fun k => (Nat.le_mul_self _).trans_eq (aux_eq_lem_13993 k x).symm) h
theorem aux_le_lem_8309 (k x : ℕ) : x ≤ aux_sym_8248 k x := Nat.le_self_pow (by positivity) x
theorem aux_lem_19385 (k : ℕ) {x y : ℕ} (h : x ≤ y) : aux_sym_8248 k x ≤ aux_sym_8248 k y := Nat.pow_le_pow_left h _
theorem aux_sym_6058.mono {R R' : ℕ} (h : aux_sym_6058 R) (h' : R ≤ R') : aux_sym_6058 R' := le_trans h h'
theorem aux_sym_6058.aux_sym_8248 {R : ℕ} (h : aux_sym_6058 R) (j : ℕ) : aux_sym_6058 (aux_sym_8248 j R) := h.mono (aux_le_lem_8309 j R)
def Le (j R a : ℕ) : Prop := aux_sym_6058 R → a ≤ aux_sym_8248 j R
namespace Le
variable {j R a b : ℕ}
theorem aux_decl_256 (h : a ≤ R) : Le j R a := fun _ => h.trans (aux_le_lem_8309 j R)
theorem aux_sym_373 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (aux_le_lem_8309 j R)
theorem aux_lem_283 (h : a ≤ 65536) : Le j R a := aux_sym_373 h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (aux_eq_lem_13993 j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.aux_sym_8248 j))).trans_eq (aux_eq_lem_13993 j R).symm)
theorem aux_sym_273 (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.aux_sym_8248 j)) hb).trans_eq ((aux_eq_lem_8616 i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := aux_sym_8248 k (x + 65536)
theorem aux_lem_30024 (k x : ℕ) : aux_sym_6058 (T k x) := (Nat.le_add_left _ _).trans (aux_le_lem_8309 k _)
theorem aux_le_lem_4708 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (aux_le_lem_8309 k _)
theorem aux_le_lem_5015 {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (aux_le_lem_2757 h _).trans (aux_lem_19385 _ (Nat.add_le_add_right h' _))
theorem aux_decl_548 {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (aux_le_lem_5015 hjk hxy)
theorem aux_sym_8093 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (aux_le_lem_4708 k x)
theorem aux_decl_769 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  aux_decl_548 ((h (aux_lem_30024 k x)).trans_eq (aux_eq_lem_8616 j k _)) hn le_rfl
theorem aux_le_lem_10082 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (aux_lem_19385 j (aux_decl_769 1 k (Le.add (j := 0) (.aux_decl_256 h) .aux_sym_373) le_rfl)).trans_eq ((aux_eq_lem_8616 _ _ _).trans (by rw [T]; congr 1; omega))
theorem aux_sym_2321 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := aux_decl_548 (aux_le_lem_10082 h) hn le_rfl
theorem aux_lem_16339 (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ AuxNs3482.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((aux_eq_lem_13993 _ _).trans_le (Nat.mul_le_mul ih ih)).trans (AuxNs3482.aux_le_lem_4 (AuxNs3482.aux_lem_30024 k x)))
theorem aux_le_lem_4592 {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem aux_le_lem_30 {a k x n : ℕ} (h : a ≤ T k x) (aux_sym_9368 : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left aux_sym_9368 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end AuxNs3482.Q
