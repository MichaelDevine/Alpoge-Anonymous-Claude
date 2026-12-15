import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs610ContainsSpecialLinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610

theorem abs_le_lem_1250 (a b x : ℕ) : absDef_436 a (absDef_436 b x) = absDef_436 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [artin_galois_eq_lem_8892, ih, show a + 1 + b = (a + b) + 1 by omega, artin_galois_eq_lem_8892]

theorem core_arithmetic_le_lem_5776 (k x : ℕ) : absDef_436 k x ≤ absDef_436 (k + 1) x := by
  rw [artin_galois_eq_lem_8892]; exact Nat.lt_two_pow_self.le

theorem core_arithmetic_le_lem_1846 {a b : ℕ} (h : a ≤ b) (x : ℕ) : absDef_436 a x ≤ absDef_436 b x :=
  monotone_nat_of_le_succ (f := fun k => absDef_436 k x) (fun k => core_arithmetic_le_lem_5776 k x) h

theorem core_arithmetic_le_lem_5336 (k x : ℕ) : x ≤ absDef_436 k x := core_arithmetic_le_lem_1846 (Nat.zero_le k) x

theorem abs_le_lem_1406 (k : ℕ) {x y : ℕ} (h : x ≤ y) : absDef_436 k x ≤ absDef_436 k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [artin_galois_eq_lem_8892, artin_galois_eq_lem_8892]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem ContainsSpecialLinear.mono {M M' : ℕ} (h : ContainsSpecialLinear M) (h' : M ≤ M') : ContainsSpecialLinear M' := le_trans h h'

theorem ContainsSpecialLinear.absDef_436 {M : ℕ} (h : ContainsSpecialLinear M) (k : ℕ) : ContainsSpecialLinear (absDef_436 k M) := h.mono (core_arithmetic_le_lem_5336 k M)

theorem ContainsSpecialLinear.log_le_lem {M : ℕ} (h : ContainsSpecialLinear M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem ContainsSpecialLinear.artin_galois_le_of_nat_deg_lem {M : ℕ} (h : ContainsSpecialLinear M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have h_le_hyp_10078 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q h_le_hyp_10078)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : ContainsSpecialLinear M) (hc : c ≤ 1000) (ha : a ≤ absDef_436 k M ^ c) : a ≤ absDef_436 (k + 1) M :=
  le_trans ha (by rw [artin_galois_eq_lem_8892]; exact (h.absDef_436 k).artin_galois_le_of_nat_deg_lem hc)

theorem core_arithmetic_le_lem_4890 {M k c a b : ℕ} (h : ContainsSpecialLinear M) (hc : c ≤ 999) (ha : a ≤ absDef_436 (k + 1) M)
    (hb : b ≤ absDef_436 k M ^ c) : a ^ b ≤ absDef_436 (k + 2) M := by
  rw [artin_galois_eq_lem_8892] at ha
  calc a ^ b ≤ (2 ^ absDef_436 k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (absDef_436 k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ absDef_436 (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = absDef_436 (k + 2) M := (artin_galois_eq_lem_8892 _ _).symm

theorem core_arithmetic_eq_lem_32 (M : ℕ) : T 0 M = M := rfl
theorem core_arithmetic_eq_lem_1086 (a b M : ℕ) : T a (absDef_436 b M) = T (a + b) M := by unfold T; rw [abs_le_lem_1250]
theorem core_arithmetic_le_lem_376 (k M : ℕ) : T (k + 1) M = 2 ^ absDef_436 k M := by unfold T; rw [artin_galois_eq_lem_8892]; push_cast; rfl
theorem convex_measure_le_lem_4204 {M : ℕ} (h : ContainsSpecialLinear M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.absDef_436 k).log_le_lem
theorem core_arithmetic_le_lem_230 {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast core_arithmetic_le_lem_1846 h M
theorem core_arithmetic_le_lem_3260 (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast abs_le_lem_1406 k h
theorem exp_le_lem_366 {M k c : ℕ} (h : ContainsSpecialLinear M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem exp_le_lem_46 {M k c : ℕ} {x : ℝ} (h : ContainsSpecialLinear M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ absDef_436 (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.absDef_436 (k + 1))
  have h1 : 3 ^ (absDef_436 k M ^ c) ≤ absDef_436 (k + 2) M := core_arithmetic_le_lem_4890 h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (absDef_436 k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (absDef_436 k M ^ c) := h2
    _ ≤ 3 ^ (absDef_436 k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end MatrixLinearNs610
