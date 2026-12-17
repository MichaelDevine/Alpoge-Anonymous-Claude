import Mathlib

set_option autoImplicit false
namespace AuxNs2186.W
def aux_sym_2532 (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem aux_eq_lem_2495 : aux_sym_2532 k j x = (ack k)^[j] x := rfl
theorem aux_eq_lem_10266 : aux_sym_2532 k (j + 1) x = ack k (aux_sym_2532 k j x) := Function.iterate_succ_apply' _ j x
theorem aux_eq_lem_4279 : aux_sym_2532 k j (aux_sym_2532 k j' x) = aux_sym_2532 k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem aux_le_lem_440 : x ≤ aux_sym_2532 k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem aux_le_lem_2605 (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : aux_sym_2532 k j x ≤ aux_sym_2532 k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem aux_le_lem_9641 : aux_sym_2532 k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [aux_eq_lem_10266, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem aux_le_lem_115 : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem aux_sym_7269 (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : aux_sym_2532 3 3 x ≤ ack k x := aux_le_lem_9641.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans aux_le_lem_115))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (aux_le_lem_115.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans aux_le_lem_115
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans aux_le_lem_115)
attribute [irreducible] aux_sym_2532
abbrev E := aux_sym_2532 7
abbrev aux_sym_5701 (k j x a : ℕ) : Prop := a ≤ aux_sym_2532 k j x
namespace aux_sym_5701
theorem aux_decl_256 (h : a ≤ x := by omega) : aux_sym_5701 k j x a := h.trans aux_le_lem_440
theorem mono (h : aux_sym_5701 k j x a) (e : j ≤ j' := by norm_num) : aux_sym_5701 k j' x a := h.trans (aux_le_lem_2605 le_rfl e le_rfl)
theorem aux_sym_387 (h : C ≤ aux_sym_2532 k' j' a) (ha : aux_sym_5701 k j x a) (e : k' ≤ k := by omega) : aux_sym_5701 k (j' + j) x C := (h.trans (aux_le_lem_2605 e le_rfl ha)).trans_eq aux_eq_lem_4279
theorem aux_sym_373 (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x a := (h.trans (aux_sym_7269 e).2).trans_eq aux_eq_lem_10266.symm
theorem pow (ha : aux_sym_5701 k j x a) (hb : aux_sym_5701 k j x b) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (aux_sym_7269 e).1)).trans_eq aux_eq_lem_10266.symm
theorem aux_sym_273 (h : a ≤ (aux_sym_2532 k j x + 2) * (aux_sym_2532 k j x + 2)) (e : 6 ≤ k) : aux_sym_5701 k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_sym_7269 e).1))).trans_eq aux_eq_lem_10266.symm
theorem mul (ha : aux_sym_5701 k j x a) (hb : aux_sym_5701 k j x b) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x (a * b) := aux_sym_273 (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : aux_sym_5701 k j x a) (hb : aux_sym_5701 k j x b) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x (a + b) := aux_sym_273 (by nlinarith) e
theorem aux_decl_289 (ha : aux_sym_5701 k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x (a + b) := aux_sym_273 (by nlinarith) e
theorem aux_sym_111 (ha : aux_sym_5701 k j x a) (e : 6 ≤ k := by omega) : aux_sym_5701 k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : aux_sym_5701 k j x a) (hb : aux_sym_5701 k j x b) : aux_sym_5701 k j x (max a b) := max_le ha hb
theorem aux_decl_214 (h : C ≤ aux_sym_2532 k b a) (ha : aux_sym_5701 (k + 1) j x a) (hb : aux_sym_5701 (k + 1) j x b) (e : 5 ≤ k := by omega) : aux_sym_5701 (k + 1) (j + 2) x C :=
  (h.trans (aux_le_lem_9641.trans (ack_mono_right _ (add hb ha)))).trans_eq aux_eq_lem_10266.symm
theorem aux_decl_240 (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ aux_sym_2532 k j (f i)) (i : ℕ) : aux_sym_5701 k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact aux_le_lem_440
  | succ i ih => exact (aux_sym_387 (h i) ih).mono (le_of_eq (by ring))
end aux_sym_5701
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := aux_sym_5701.mono (j := 3) (.pow (.aux_decl_289 .aux_decl_256) (.pow (.aux_decl_289 .aux_decl_256) .aux_sym_373))
end AuxNs2186.W
