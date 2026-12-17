module

public import Proofs.Measure.MeasureGaloisIntermediateField2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327

open aux_sym_10207 aux_sym_10207.AuxNs214

theorem aux_le_lem_6723 (A x : ℝ) : 10 ≤ aux_sym_3966 A x := by
  unfold aux_sym_3966; omega

theorem aux_eq_lem_581 {A x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) = x ^ (2 * A + 7) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem aux_le_lem_4640 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    2 ^ 10 * x ^ (2 * A + 7) ≤ (2 : ℝ) ^ aux_sym_3966 A x := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : x ^ (2 * A + 7) ≤ (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) := by
    rw [← aux_eq_lem_581 (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  unfold aux_sym_3966
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ⌈(2 * A + 7) * Real.logb 2 x⌉₊]

theorem aux_le_lem_9386 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (2 : ℝ) ^ aux_sym_3966 A x ≤ 2 ^ 11 * x ^ (2 * A + 7) := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ 2 * x ^ (2 * A + 7) := by
    rw [← aux_eq_lem_581 (by linarith)]
    calc (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy).le
      _ = 2 * (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [Real.rpow_natCast] at h1
  unfold aux_sym_3966
  rw [pow_add]
  have : (2 : ℝ) ^ 11 = 2 * 2 ^ 10 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 10]

theorem aux_le_lem_10571 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (aux_sym_3966 A x : ℝ) ≤ (2 * A + 7) * Real.logb 2 x + 11 := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  unfold aux_sym_3966
  push_cast
  linarith [Nat.ceil_lt_add_one hy]

end aux_sym_10207.AuxNs214.AuxNs2327
