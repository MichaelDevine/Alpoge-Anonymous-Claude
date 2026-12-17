import Mathlib
import Proofs.Integration.IntegralMvpolyPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566

theorem aux_eq_lem_8616 (a b x : ℕ) : aux_sym_8248 a (aux_sym_8248 b x) = aux_sym_8248 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [aux_eq_lem_13993, ih, show a + 1 + b = (a + b) + 1 by omega, aux_eq_lem_13993]

theorem aux_le_lem_9098 (k x : ℕ) : aux_sym_8248 k x ≤ aux_sym_8248 (k + 1) x := by
  rw [aux_eq_lem_13993]; exact Nat.lt_two_pow_self.le

theorem aux_le_lem_2757 {a b : ℕ} (h : a ≤ b) (x : ℕ) : aux_sym_8248 a x ≤ aux_sym_8248 b x :=
  monotone_nat_of_le_succ (f := fun k => aux_sym_8248 k x) (fun k => aux_le_lem_9098 k x) h

theorem aux_le_lem_8309 (k x : ℕ) : x ≤ aux_sym_8248 k x := aux_le_lem_2757 (Nat.zero_le k) x

theorem aux_lem_19385 (k : ℕ) {x y : ℕ} (h : x ≤ y) : aux_sym_8248 k x ≤ aux_sym_8248 k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [aux_eq_lem_13993, aux_eq_lem_13993]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem aux_sym_6058.mono {M M' : ℕ} (h : aux_sym_6058 M) (h' : M ≤ M') : aux_sym_6058 M' := le_trans h h'

theorem aux_sym_6058.aux_sym_8248 {M : ℕ} (h : aux_sym_6058 M) (k : ℕ) : aux_sym_6058 (aux_sym_8248 k M) := h.mono (aux_le_lem_8309 k M)

theorem aux_sym_6058.aux_lem_29 {M : ℕ} (h : aux_sym_6058 M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem aux_sym_6058.aux_sym_32 {M : ℕ} (h : aux_sym_6058 M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have h_step_35852 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q h_step_35852)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : aux_sym_6058 M) (hc : c ≤ 1000) (ha : a ≤ aux_sym_8248 k M ^ c) : a ≤ aux_sym_8248 (k + 1) M :=
  le_trans ha (by rw [aux_eq_lem_13993]; exact (h.aux_sym_8248 k).aux_sym_32 hc)

theorem aux_lem_23716 {M k c a b : ℕ} (h : aux_sym_6058 M) (hc : c ≤ 999) (ha : a ≤ aux_sym_8248 (k + 1) M)
    (hb : b ≤ aux_sym_8248 k M ^ c) : a ^ b ≤ aux_sym_8248 (k + 2) M := by
  rw [aux_eq_lem_13993] at ha
  calc a ^ b ≤ (2 ^ aux_sym_8248 k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (aux_sym_8248 k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ aux_sym_8248 (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = aux_sym_8248 (k + 2) M := (aux_eq_lem_13993 _ _).symm

theorem aux_lem_70 (M : ℕ) : T 0 M = M := rfl
theorem aux_eq_lem_798 (a b M : ℕ) : T a (aux_sym_8248 b M) = T (a + b) M := by unfold T; rw [aux_eq_lem_8616]
theorem aux_lem_1602 (k M : ℕ) : T (k + 1) M = 2 ^ aux_sym_8248 k M := by unfold T; rw [aux_eq_lem_13993]; push_cast; rfl
theorem aux_sym_10604 {M : ℕ} (h : aux_sym_6058 M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.aux_sym_8248 k).aux_lem_29
theorem aux_le_lem_271 {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast aux_le_lem_2757 h M
theorem aux_le_lem_5015 (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast aux_lem_19385 k h
theorem aux_le_lem_5730 {M k c : ℕ} (h : aux_sym_6058 M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem exp_le_lem_19 {M k c : ℕ} {x : ℝ} (h : aux_sym_6058 M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ aux_sym_8248 (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.aux_sym_8248 (k + 1))
  have h1 : 3 ^ (aux_sym_8248 k M ^ c) ≤ aux_sym_8248 (k + 2) M := aux_lem_23716 h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (aux_sym_8248 k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (aux_sym_8248 k M ^ c) := h2
    _ ≤ 3 ^ (aux_sym_8248 k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end AuxNs1566
