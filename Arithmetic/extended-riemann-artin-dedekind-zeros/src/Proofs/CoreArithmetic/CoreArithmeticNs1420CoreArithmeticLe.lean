module
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe106

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs1420

theorem core_arithmetic_le_lem_104 {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (h_step_hyp_49020 : Y < P) (coreArithmeticDef_1504 : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (coreArithmeticDef_776 : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have core_arithmetic_exists_lem_828 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_mem_hyp_4368 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have val_fld_6544 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_le_hyp_3708 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1284
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ h_le_hyp_3708) hY
  have h_mvpoly_poly_hyp_42 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have artin_galois_eq_lem_4406 : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, h_mvpoly_poly_hyp_42, one_pow, mul_one]
  have h_step_hyp_8786 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, h_mvpoly_poly_hyp_42, one_mul]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have h_mem_hyp_1054 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have norm_le_lem_26 : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have h_lt_hyp_976 : (0 : ℝ) ≤ k * t := by linarith
  have core_arithmetic_eq_lem_17526 : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have h_le_hyp_2218 : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [coreArithmeticDef_1504]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_lt_hyp_976 _) h_mem_hyp_4368).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_lt_hyp_976 _) _) e (by positivity)
  have h_step_hyp_31158 : r ≤ Y := by
    rw [coreArithmeticDef_1504]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_le_hyp_11368 (inv_le_one_of_one_le₀ core_arithmetic_exists_lem_828)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [coreArithmeticDef_1504]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) h_mem_hyp_4368
  have hr0 : 0 ≤ r := by rw [coreArithmeticDef_1504]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) core_arithmetic_eq_lem_1284) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) core_arithmetic_eq_lem_17526 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := h_le_hyp_2218
  have h_le_hyp_14932 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_15282 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_le_hyp_1726 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have h_eq_hyp_1202 : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_15282) hrk
  have h_le_hyp_14564 : S ^ 1000 ≤ Y := h_eq_hyp_1202.trans h_step_hyp_31158
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  have h_step_hyp_58398 : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul h_le_hyp_14932 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := artin_galois_eq_lem_4406 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have h_le_hyp_3206 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have h_le_hyp_6222 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left h_le_hyp_3206 (by positivity)
  have h_log_height_hyp : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [coreArithmeticDef_776]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have h_lt_hyp_1960 : r * u ^ 200 < (H : ℝ) + 1 := by rw [coreArithmeticDef_776]; exact Nat.lt_floor_add_one _
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by linarith
  have h_step_hyp_7586 : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have h_step_hyp_52890 : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (mvpoly_poly_ideal_exists_lem_42 200 (200 * d) (by omega)) h_mem_hyp_2608.le
  have h_le_hyp_8682 : u ^ 200 ≤ 1 / 100 := by
    have := mvpoly_poly_ideal_exists_lem_42 1 200 (by norm_num); rw [pow_one] at this; linarith
  have mvpoly_poly_eq_lem_1986 : 1 ≤ H := by exact_mod_cast h_le_hyp_1782
  have polynomial_rings_eq_lem_4406 : k ≤ H := by rw [coreArithmeticDef_776]; apply Nat.le_floor; linarith
  have polynomial_rings_eq_lem_3516 : 2 * H ^ d + k + 1 ≤ P := by
    have h_le_hyp_13066 : Y + 1 ≤ P := h_step_hyp_49020
    have h_le_hyp_14752 : (Y : ℝ) + 1 ≤ P := by exact_mod_cast h_le_hyp_13066
    have e1 := mul_le_mul_of_nonneg_left h_le_hyp_8682 h_mem_hyp_2608.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have polynomial_rings_exists_lem_690 : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul norm_le_lem_26 hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := h_step_hyp_8786 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have matrix_linear_eq_lem_9940 : u ^ 199 ≤ 1 / 100 := by
      have := mvpoly_poly_ideal_exists_lem_42 1 199 (by norm_num); rw [pow_one] at this; linarith
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 hr0
    linarith
  have core_arithmetic_le_lem_4402 : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have h_step_hyp_6958 : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_hyp_60864 : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul h_step_hyp_60864 h_step_hyp_31158 hr0 h_mem_hyp_2608.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have val_fld_2500 : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := h_step_hyp_8786 199
    have matrix_linear_eq_lem_9940 : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := mvpoly_poly_ideal_exists_lem_42 1 199 (by norm_num); rw [pow_one] at this; linarith
    have matrix_linear_eq_lem_662 : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ matrix_linear_eq_lem_662 matrix_linear_eq_lem_9940) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast h_step_hyp_49020
  exact ⟨⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, val_fld_2500, core_arithmetic_le_lem_4402⟩, h_le_hyp_1782, h_step_hyp_7586, by linarith, hr0, h_le_hyp_14564⟩

theorem core_arithmetic_le_of_sqrt_lem {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (h_step_hyp_49946 : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (h_step_hyp_48100 : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (h_step_hyp_22512 : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have h_mvpoly_poly_hyp_42 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, h_mvpoly_poly_hyp_42, one_pow, one_mul]
  have h_step_hyp_8786 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have h_mem_hyp_1054 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_le_hyp_11080 : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have h_step_hyp_20084 : (d : ℝ) ≤ S := hd.trans h_mem_hyp_1054
  have h_step_hyp_61424 : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) h_step_hyp_48100
  have h_le_hyp_8702 : 0 ≤ τ := by
    rw [h_step_hyp_22512]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) h_step_hyp_61424)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [h_step_hyp_22512]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right h_le_hyp_11080 (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX h_step_hyp_61424 (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have matrix_linear_eq_lem_9940 : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have matrix_linear_eq_lem_662 : S * u ^ 1000 = u ^ 999 := h_step_hyp_8786 999
    have matrix_linear_eq_lem_8308 := mvpoly_poly_ideal_exists_lem_42 198 999 (by norm_num)
    have core_arithmetic_eq_lem_18972 := mvpoly_poly_ideal_exists_lem_42 198 1000 (by norm_num)
    linarith
  have h_le_hyp_13998 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := polynomial_rings_eq_of_mvpoly_poly_lem_560 196 2; have := pow_pos hu0 196
    linarith
  have h_le_hyp_14840 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := polynomial_rings_eq_of_mvpoly_poly_lem_560 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 h_le_hyp_13998 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨h_le_hyp_8702, h_le_hyp_14840, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_8702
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

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs1420
