import Proofs.MvPolynomial.MvpolyRingHomComplex14

set_option autoImplicit false
namespace AuxNs5875
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_17 aux_sym_1701)
open aux_sym_3620 (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem aux_le_lem_5141 (k x : ℕ) : aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, aux_sym_3620.aux_sym_8248]; omega
theorem aux_le_lem_7292 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (aux_le_lem_5141 _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem aux_le_lem_10503 (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((aux_le_lem_7292 _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem aux_le_lem_6523 (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem aux_lem_27089 {z : ℂ} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : AuxStruct114 F)
include g
theorem aux_lt_lem_777 (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((aux_le_lem_6523 (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem aux_le_lem_8743 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (aux_lt_lem_777 g x).le) h R
theorem aux_le_lem_9924 (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem aux_le_lem_461 (b : aux_sym_6058 R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((aux_le_lem_10503 (by omega) (by omega)).trans (aux_le_lem_6523 (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (aux_le_lem_9924 g h)
theorem aux_le_lem_3118 (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (aux_le_lem_9924 g ih)
theorem aux_le_lem_3524 (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ aux_sym_4729.aux_sym_17 (aux_sym_8270 F) R := by
  rw [aux_sym_4729.aux_sym_17, aux_sym_8270, ← Function.iterate_mul]
  exact aux_le_lem_8743 g (h.trans (Nat.mul_le_mul_left _ ((aux_lt_lem_777 g R).trans_le (aux_le_lem_8743 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem aux_lem_10807 : AuxStruct114 (aux_sym_8270 F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (aux_le_lem_8743 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem aux_lem_20590 : AuxStruct114 (aux_sym_4729.aux_sym_17 F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (aux_le_lem_8743 g (g.mono h) _),
  fun R => (g.le R).trans (aux_le_lem_8743 (m := 1) g (Nat.zero_lt_of_lt (aux_lt_lem_777 g R)) R)⟩
end AuxNs5875
