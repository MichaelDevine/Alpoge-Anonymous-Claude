module

public import Proofs.ArtinGalois.ArtinGaloisNs38CombinatoricsGraph260

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38

theorem log_le_lem_1046 (A x : ℝ) : 10 ≤ combinatoricsGraphDef_260 A x := by
  unfold combinatoricsGraphDef_260; omega

theorem log_eq_lem_8 {A x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) = x ^ (2 * A + 7) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem core_arithmetic_le_lem_3036 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    2 ^ 10 * x ^ (2 * A + 7) ≤ (2 : ℝ) ^ combinatoricsGraphDef_260 A x := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : x ^ (2 * A + 7) ≤ (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) := by
    rw [← log_eq_lem_8 (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  unfold combinatoricsGraphDef_260
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ⌈(2 * A + 7) * Real.logb 2 x⌉₊]

theorem core_arithmetic_le_lem_5962 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (2 : ℝ) ^ combinatoricsGraphDef_260 A x ≤ 2 ^ 11 * x ^ (2 * A + 7) := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ 2 * x ^ (2 * A + 7) := by
    rw [← log_eq_lem_8 (by linarith)]
    calc (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy).le
      _ = 2 * (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [Real.rpow_natCast] at h1
  unfold combinatoricsGraphDef_260
  rw [pow_add]
  have : (2 : ℝ) ^ 11 = 2 * 2 ^ 10 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 10]

theorem log_le_lem_1620 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (combinatoricsGraphDef_260 A x : ℝ) ≤ (2 * A + 7) * Real.logb 2 x + 11 := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  unfold combinatoricsGraphDef_260
  push_cast
  linarith [Nat.ceil_lt_add_one hy]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
