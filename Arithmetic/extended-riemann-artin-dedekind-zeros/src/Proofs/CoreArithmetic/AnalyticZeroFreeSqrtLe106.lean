module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace CoreArithmeticNs2884

private lemma sqrt_le_lem_106 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ x = r ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hy : 0 < 1 - r ^ 2 := by linarith
  have ha : r * -Real.log r ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    have h' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hb : (1 - r ^ 2) * -Real.log (1 - r ^ 2) ≤ r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : (1 - r ^ 2) * (1 - r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hc : r ^ 2 * -Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * r)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  linarith

private lemma polynomial_rings_eq_lem_388 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ a * S⁻¹ ^ (b + a) = S⁻¹ ^ b := by
  rw [pow_add, mul_comm (S⁻¹ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, one_mul]

private lemma core_arithmetic_eq_lem_15294 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ (b + a) * S⁻¹ ^ a = S ^ b := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, mul_one]


def convexMeasureDef_14 (Y : ℕ) (S : ℝ) : ℕ := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def IsPrimeSumPrimeLePred (P n N' : ℕ) : ℝ := 2 * (P : ℝ) ^ n / N'

def logSqrtDef_10 (S : ℝ) (P n N' : ℕ) : ℝ :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * IsPrimeSumPrimeLePred P n N') + 4 * IsPrimeSumPrimeLePred P n N' * (n * Real.log P))

def logPrimeSumDef_10 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * IsPrimeSumPrimeLePred P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (convexMeasureDef_14 Y S : ℝ) / Y

def logSqrtDef_2 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * Real.sqrt (3 * logPrimeSumDef_10 S P n Y N' ^ ((3 : ℝ) / 4) + logPrimeSumDef_10 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

def sqrt_le_lem_166 (S : ℝ) (k : ℕ) : ℝ := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_34 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (h_step_hyp_49020 : Y < P) (h_step_hyp_23138 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ convexMeasureDef_14 Y S ∧ convexMeasureDef_14 Y S ≤ P ∧ convexMeasureDef_14 Y S ≤ Y ∧ P ≤ Y + convexMeasureDef_14 Y S ∧ 4 * convexMeasureDef_14 Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * convexMeasureDef_14 Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ convexMeasureDef_14 Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ IsPrimeSumPrimeLePred P n N' ∧ IsPrimeSumPrimeLePred P n N' ≤ 1 / 8 ∧ IsPrimeSumPrimeLePred P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ logPrimeSumDef_10 S P n Y N' ∧ logPrimeSumDef_10 S P n Y N' ≤ 1) ∧
    (logSqrtDef_10 S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * logSqrtDef_2 S P n Y N' + sqrt_le_lem_166 S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / convexMeasureDef_14 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / convexMeasureDef_14 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at h_step_hyp_23138 ⊢
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_mvpoly_poly_hyp_42 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [← hu]; exact polynomial_rings_eq_lem_388 hS0.ne' a b
  have artin_galois_eq_lem_4406 : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [← hu]; exact core_arithmetic_eq_lem_15294 hS0.ne' a b
  have h_step_hyp_8786 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have h_lt_hyp_1928 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ m d : ℕ, u ^ (m + d) ≤ u ^ m * (1 / 100) ^ d := fun m d => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 d) (pow_nonneg hu0.le m)
  have val_fld_6544 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have core_arithmetic_eq_lem_17526 : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]
    exact mul_le_mul hk ht (by positivity) (by positivity)
  have h_step_hyp_15586 : (k : ℝ) ^ 4 * S ^ 1000 ≤ Y := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) core_arithmetic_eq_lem_1284) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) core_arithmetic_eq_lem_17526 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ Y := hY
  have h_le_hyp_14932 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_15282 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_le_hyp_1726 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have h_le_hyp_14564 : S ^ 1000 ≤ Y := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_15282) h_step_hyp_15586
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by linarith
  have h_step_hyp_58398 : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul h_le_hyp_14932 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ Y * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := artin_galois_eq_lem_4406 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_right h_step_hyp_15586 (pow_nonneg hu0.le 200)
  have h_le_hyp_3206 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have h_le_hyp_6222 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left h_le_hyp_3206 (by positivity)
  have h_log_height_hyp : (100 : ℝ) ≤ Y * u ^ 200 := by linarith
  have h_le_hyp_12044 : (100 : ℝ) ≤ Y * u ^ 230 := by
    have e : S ^ 1000 * u ^ 230 = S ^ 770 := artin_galois_eq_lem_4406 230 770
    have e2 : (100 : ℝ) ≤ S ^ 770 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right h_le_hyp_14564 (pow_nonneg hu0.le 230)
    linarith
  have hH : (convexMeasureDef_14 Y S : ℝ) ≤ Y * u ^ 200 := by
    rw [← hu]; exact Nat.floor_le (by positivity)
  have h_lt_hyp_1960 : Y * u ^ 200 < (convexMeasureDef_14 Y S : ℝ) + 1 := by
    rw [← hu]; exact Nat.lt_floor_add_one _
  have h_le_hyp_1782 : (1 : ℝ) ≤ convexMeasureDef_14 Y S := by linarith
  have h_step_hyp_7586 : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * convexMeasureDef_14 Y S := by linarith
  have h_step_hyp_7008 : (convexMeasureDef_14 Y S : ℝ) ≤ Y := le_trans hH (mul_le_of_le_one_right h_mem_hyp_2608.le (h_lt_hyp_1928 200))
  have h_step_hyp_25570 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_eq_hyp_3462 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, h_step_hyp_25570, mul_one]
  have h_step_hyp_48602 := mul_le_mul_of_nonneg_right h_step_hyp_7586 (pow_nonneg hu0.le 800)
  have h_step_hyp_31808 : (Y : ℝ) < P := by exact_mod_cast h_step_hyp_49020
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [h_lt_hyp_1928 300]) h_mem_hyp_2608.le
    linarith
  have h_lt_hyp_424 : (1 : ℝ) ≤ 2 * Y := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (Y : ℝ) * N' := lt_of_lt_of_le (pow_pos (by linarith) _) hq
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 ≤ Real.log (2 * Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hln : ((n : ℝ) + 6) * Real.log (2 * Y) ≤ S / 2 := by
    have := Real.log_le_log (pow_pos (by linarith) (n + 6)) hq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hn : (n : ℝ) + 6 ≤ S / 2 := by
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity : (0 : ℝ) ≤ n + 6)
    linarith
  have h_le_hyp_10786 : (n : ℝ) * Real.log P ≤ S / 2 := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hP2) (Nat.cast_nonneg n)
    have e2 : 0 ≤ Real.log (2 * Y) := by linarith
    linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' h_mem_hyp_2608
  have h_le_hyp_6028 : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ h_le_hyp_11368
  have h_step_hyp_7014 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_le_hyp_11368 (show 5 ≠ 0 by norm_num); linarith
  have h_le_hyp_118 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_le_hyp_10494 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ h_lt_hyp_424
  have h_mem_hyp_3346 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hN' : (2 * (Y : ℝ)) ^ n ≤ N' := le_trans (le_mul_of_one_le_right (by positivity) h_le_hyp_118) hN
  have h_le_hyp_1056 : 64 * (Y : ℝ) ^ 5 ≤ N' := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_10494) hN
  have val_fld_4070 : (0 : ℝ) < N' := by linarith
  have h_mem_hyp_1758 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_le_hyp_14564 (pow_nonneg hu0.le 1000)
    linarith
  have h_eq_hyp_1932 : u ^ 1000 ≤ 1 / 100 := by
    have := mvpoly_poly_ideal_exists_lem_42 1 1000 (by norm_num); rw [pow_one] at this; linarith
  have h_le_hyp_1980 : IsPrimeSumPrimeLePred P n N' ≤ u ^ 1000 := by
    unfold IsPrimeSumPrimeLePred
    rw [div_le_iff₀ val_fld_4070]
    have e2 := mul_le_mul h_step_hyp_7014 h_mem_hyp_3346 (by positivity) (by positivity)
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_mem_hyp_1758
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have h_le_hyp_5080 : 0 ≤ IsPrimeSumPrimeLePred P n N' := by unfold IsPrimeSumPrimeLePred; positivity
  have val_fld_1674 : 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ 4 * u ^ 1000 := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_mem_hyp_3346 (by linarith) (by positivity) (by positivity)
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h_mem_hyp_1758 val_fld_4070.le
    linarith
  have val_fld_2138 : 16 * (convexMeasureDef_14 Y S : ℝ) / Y ≤ 16 * u ^ 200 := by
    rw [div_le_iff₀ h_mem_hyp_2608]; linarith
  have h_le_hyp_3010 : logPrimeSumDef_10 S P n Y N' ≤ 24 * u ^ 200 := by
    unfold logPrimeSumDef_10
    have := mvpoly_poly_ideal_exists_lem_42 200 1000 (by norm_num)
    linarith
  have h_le_hyp_2906 : 0 ≤ logPrimeSumDef_10 S P n Y N' := by unfold logPrimeSumDef_10 IsPrimeSumPrimeLePred; positivity
  have h_le_hyp_13998 : logPrimeSumDef_10 S P n Y N' ≤ u ^ 196 := by
    have e : u ^ 200 ≤ u ^ 196 * (1 / 100) ^ 4 := polynomial_rings_eq_of_mvpoly_poly_lem_560 196 4
    have := pow_pos hu0 196
    linarith
  have hx0 : 0 ≤ 4 * IsPrimeSumPrimeLePred P n N' := by linarith
  have hx1 : 4 * IsPrimeSumPrimeLePred P n N' ≤ 4 * u ^ 1000 := by linarith
  have hsx : Real.sqrt (4 * IsPrimeSumPrimeLePred P n N') ≤ 2 * u ^ 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (2 * u ^ 500) ^ 2 = 4 * u ^ 1000 := by ring
    rw [e]; exact hx1
  have h_step_hyp_1538 := sqrt_le_lem_106 hx0 (by linarith)
  have hinner : Real.binEntropy (4 * IsPrimeSumPrimeLePred P n N') + 4 * IsPrimeSumPrimeLePred P n N' * (n * Real.log P) ≤
      16 * u ^ 498 := by
    have e1 := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log P ≤ S by linarith) hx0
    have e2 := mul_le_mul_of_nonneg_right hx1 hS0.le
    have matrix_linear_eq_lem_9940 : S * u ^ 1000 = u ^ 999 := h_step_hyp_8786 999
    have matrix_linear_eq_lem_662 := mvpoly_poly_ideal_exists_lem_42 498 500 (by norm_num)
    have matrix_linear_eq_lem_8308 := mvpoly_poly_ideal_exists_lem_42 498 999 (by norm_num)
    have core_arithmetic_eq_lem_18972 := mvpoly_poly_ideal_exists_lem_42 498 1000 (by norm_num)
    linarith
  have h_le_hyp_11142 : logSqrtDef_10 S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    unfold logSqrtDef_10
    have hs : Real.sqrt (Real.binEntropy (4 * IsPrimeSumPrimeLePred P n N') + 4 * IsPrimeSumPrimeLePred P n N' * (n * Real.log P)) ≤
        4 * u ^ 249 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 249; linarith, ?_⟩
      have e : (4 * u ^ 249) ^ 2 = 16 * u ^ 498 := by ring
      rw [e]; exact hinner
    have hA : S + n + 2 ≤ 3 * S := by linarith
    have e := mul_le_mul hA hs (Real.sqrt_nonneg _) (by linarith)
    have e2 : S * u ^ 249 = u ^ 248 := h_step_hyp_8786 248
    have matrix_linear_eq_lem_9940 := mvpoly_poly_ideal_exists_lem_42 62 248 (by norm_num)
    have matrix_linear_eq_lem_662 : u ^ 62 ≤ u ^ 60 * (1 / 100) ^ 2 := polynomial_rings_eq_of_mvpoly_poly_lem_560 60 2
    have matrix_linear_eq_lem_8308 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have core_arithmetic_eq_lem_18972 := pow_pos hu0 60
    linarith
  have hrp : logPrimeSumDef_10 S P n Y N' ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc logPrimeSumDef_10 S P n Y N' ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_2906 h_le_hyp_13998 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  have h_le_hyp_534 : logSqrtDef_2 S P n Y N' ≤ 4 * u ^ 73 := by
    unfold logSqrtDef_2
    have hs : Real.sqrt (3 * logPrimeSumDef_10 S P n Y N' ^ ((3 : ℝ) / 4) +
        logPrimeSumDef_10 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2)) ≤ 2 * u ^ 73 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
      have e1 : logPrimeSumDef_10 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2) ≤ u ^ 196 * (S + 2) :=
        calc _ ≤ logPrimeSumDef_10 S P n Y N' * (S + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_2906
          _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right h_le_hyp_13998 (by linarith)
      have e2 : S * u ^ 196 = u ^ 195 := h_step_hyp_8786 195
      have matrix_linear_eq_lem_9940 := mvpoly_poly_ideal_exists_lem_42 148 195 (by norm_num)
      have matrix_linear_eq_lem_662 := mvpoly_poly_ideal_exists_lem_42 148 196 (by norm_num)
      have matrix_linear_eq_lem_8308 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 147 1
      have core_arithmetic_eq_lem_18972 := mvpoly_poly_ideal_exists_lem_42 146 147 (by norm_num)
      have h_eq_hyp_5750 : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
      rw [h_eq_hyp_5750]
      linarith
    linarith
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht
  have h_step_hyp_43844 : sqrt_le_lem_166 S k ≤ 20 * u ^ 298 := by
    unfold sqrt_le_lem_166
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have prop_fld_1940 : (k : ℝ) ^ 3 / convexMeasureDef_14 Y S ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have matrix_linear_eq_lem_9940 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
    linarith
  have h_step_hyp_11482 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ +
      (k : ℝ) ^ 3 / convexMeasureDef_14 Y S)) ≤ u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / convexMeasureDef_14 Y S ≤ 3 * u ^ 30 := by
      have e1 := mvpoly_poly_ideal_exists_lem_42 31 300 (by norm_num)
      have e2 := mvpoly_poly_ideal_exists_lem_42 31 800 (by norm_num)
      have matrix_linear_eq_lem_9940 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 30 1
      have matrix_linear_eq_lem_662 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have matrix_linear_eq_lem_9940 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := polynomial_rings_eq_of_mvpoly_poly_lem_560 16 10
    have matrix_linear_eq_lem_662 := pow_pos hu0 16
    have matrix_linear_eq_lem_8308 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [matrix_linear_eq_lem_8308]
    linarith
  have h_sum_hyp_234 : (k : ℝ) * (k + 1) / convexMeasureDef_14 Y S * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have h_le_hyp_916 : (k : ℝ) * (k + 1) / convexMeasureDef_14 Y S ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have matrix_linear_eq_lem_9940 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
      have matrix_linear_eq_lem_662 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right h_le_hyp_916 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := mvpoly_poly_ideal_exists_lem_42 10 798 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := polynomial_rings_eq_of_mvpoly_poly_lem_560 8 2
    have matrix_linear_eq_lem_662 := pow_pos hu0 8
    linarith
  refine ⟨⟨by linarith, by linarith, core_arithmetic_eq_lem_1284, ?_, ?_, h_step_hyp_49020.le, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, h_le_hyp_5080, by linarith, ?_, h_le_hyp_2906, ?_⟩,
    ⟨h_le_hyp_11142, ?_, pow_le_one₀ (by positivity) (h_lt_hyp_1928 30), h_lt_hyp_1928 30⟩, h_step_hyp_11482, h_sum_hyp_234⟩
  · exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  · have e1 : (1 : ℝ) ≤ (k : ℝ) * t := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1284
    have e2 : (k : ℝ) * t ≤ ((k : ℝ) * t) ^ 300 := le_self_pow₀ e1 (by norm_num)
    linarith
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · exact_mod_cast h_le_hyp_1782
  · exact_mod_cast (show (convexMeasureDef_14 Y S : ℝ) ≤ P by linarith)
  · exact_mod_cast h_step_hyp_7008
  · have e1 := mvpoly_poly_ideal_exists_lem_42 201 300 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 201 ≤ u ^ 200 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 200 1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans matrix_linear_eq_lem_9940) h_mem_hyp_2608.le
    exact_mod_cast (show (P : ℝ) ≤ Y + convexMeasureDef_14 Y S by linarith)
  · have e0 : u ^ 200 ≤ 1 / 100 := by
      have := mvpoly_poly_ideal_exists_lem_42 1 200 (by norm_num); rw [pow_one] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left e0 h_mem_hyp_2608.le
    exact_mod_cast (show 4 * (convexMeasureDef_14 Y S : ℝ) + k ≤ P by linarith)
  · have e1 := mvpoly_poly_ideal_exists_lem_42 231 300 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 231 ≤ u ^ 230 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 230 1
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left (e1.trans matrix_linear_eq_lem_9940) h_mem_hyp_2608.le
    have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_left h_lt_hyp_1960.le (pow_nonneg hu0.le 30)
    have h_eq_hyp_5750 := h_lt_hyp_1928 30
    linarith
  · exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ N' by linarith)
  · unfold convexMeasureDef_14
    apply Nat.le_floor
    rw [hu]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 5 ≤ 1000 by norm_num); linarith
  · exact_mod_cast h_mem_hyp_3346.trans hN'
  · exact_mod_cast (pow_le_pow_left₀ hP0.le hP2 (n + 1)).trans
      ((pow_le_pow_right₀ h_lt_hyp_424 (by omega)).trans hq)
  · exact h_le_hyp_1980.trans (mvpoly_poly_ideal_exists_lem_42 20 1000 (by norm_num))
  · have := h_lt_hyp_1928 196; linarith
  · have e1 := mvpoly_poly_ideal_exists_lem_42 61 73 (by norm_num)
    have e2 := mvpoly_poly_ideal_exists_lem_42 61 298 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 60 1
    have matrix_linear_eq_lem_8308 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have core_arithmetic_eq_lem_18972 := pow_pos hu0 60
    rw [matrix_linear_eq_lem_8308]
    linarith

end CoreArithmeticNs2884
end AnalyticZeroFree
