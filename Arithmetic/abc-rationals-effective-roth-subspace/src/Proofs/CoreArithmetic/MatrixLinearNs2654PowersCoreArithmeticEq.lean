import Proofs.PolynomialRings.CoreArithmeticNs200PolynomialRings1178

namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple CoreArithmeticNs200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem core_arithmetic_eq_lem_550 (k s : ℕ) (hk : 1 ≤ k) :
    polynomialRingsDef_56 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : polynomialRingsDef_1178 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold polynomialRingsDef_1178; field_simp
  unfold polynomialRingsDef_56 polynomialRingsDef_958 polynomialRingsDef_1106
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold polynomialRingsDef_1178
  push_cast
  field_simp
  ring

theorem core_arithmetic_le_lem_3708 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem core_arithmetic_eq_lem_15026 (k s : ℕ) (hk : 1 ≤ k) :
    polynomialRingsDef_436 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold polynomialRingsDef_436
  rw [core_arithmetic_eq_lem_550 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem core_arithmetic_lt_lem_122 (k s : ℕ) (hk : 1 ≤ k) : 0 < polynomialRingsDef_56 k s := by
  have hX2 := core_arithmetic_le_lem_3708 k s hk
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [core_arithmetic_eq_lem_550 k s hk]
  exact one_div_pos.mpr h_norm_lt_hyp_42

section powers
variable {a k s : ℕ}

theorem core_arithmetic_le_lem_2904 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem core_arithmetic_le_lem_4406 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := core_arithmetic_le_lem_2904 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem core_arithmetic_le_lem_2774 (hk : 1 ≤ k) (hs : s ≤ a) : polynomialRingsDef_302 k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * polynomialRingsDef_1178 k) = 4 * (k : ℝ) ^ 4 := by
    unfold polynomialRingsDef_1178; field_simp; ring
  have hc : polynomialRingsDef_958 k s 1 * polynomialRingsDef_1178 k = 20 * (k : ℝ) ^ 2 * polynomialRingsDef_56 k s := by
    unfold polynomialRingsDef_56; field_simp
  have q := core_arithmetic_le_lem_2904 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (core_arithmetic_le_lem_4406 hk hs)
  unfold polynomialRingsDef_302
  rw [he, hc, core_arithmetic_eq_lem_550 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end ExplicitBounds.MatrixLinearNs2654
