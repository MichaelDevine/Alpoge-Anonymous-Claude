module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2018

theorem core_arithmetic_le_lem_346 {C n : ℕ} {S T hi : ℝ} {Y q : ℕ} (hC : 1 ≤ C) (hS : 100 ≤ S) (hhi : 1 ≤ hi)
    (hn : 1 ≤ n) (h_le_hyp_15186 : n * Real.log (2 * Y) ≤ T) (hY : (hi * S) ^ C ≤ Y) (hq : (Y : ℝ) ^ n * (hi * S) ^ C ≤ q)
    (h_step_hyp_43328 : (q : ℝ) ≤ Real.exp T) :
    (C : ℝ) ≤ T ∧ (n : ℝ) ≤ T ∧ Real.log (2 * Y) ≤ T ∧ 100 ≤ (Y : ℝ) ∧ Real.log hi ≤ T := by
  have h_poly_hyp_94 : 100 ≤ hi * S := by nlinarith
  have h_le_hyp_12276 : hi * S ≤ (hi * S) ^ C := le_self_pow₀ (by linarith) (by omega)
  have h_le_hyp_828 : (100 : ℝ) ≤ Y := by linarith
  have h_step_hyp_32994 : 1 ≤ (Y : ℝ) ^ n := one_le_pow₀ (by linarith)
  have h_step_hyp_59636 : (hi * S) ^ C ≤ q := le_trans (le_mul_of_one_le_left (by positivity) h_step_hyp_32994) hq
  have diff_on_diff_exists_lem_8 : (C : ℝ) * Real.log (hi * S) ≤ T := by
    rw [← Real.log_pow]
    calc Real.log ((hi * S) ^ C) ≤ Real.log (Real.exp T) := Real.log_le_log (by positivity) (h_step_hyp_59636.trans h_step_hyp_43328)
      _ = T := Real.log_exp T
  have val_fld_1682 : ∀ x : ℝ, 100 ≤ x → 1 ≤ Real.log x := fun x hx => by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have val_fld_5610 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_mem_hyp_2646 := val_fld_1682 _ h_poly_hyp_94
  have h_eq_hyp_1020 := val_fld_1682 (2 * Y) (by linarith)
  refine ⟨?_, ?_, ?_, h_le_hyp_828, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity) h_mem_hyp_2646).trans diff_on_diff_exists_lem_8
  · exact (le_mul_of_one_le_right (by positivity) h_eq_hyp_1020).trans h_le_hyp_15186
  · exact (le_mul_of_one_le_left (by linarith) hn1).trans h_le_hyp_15186
  · calc Real.log hi ≤ Real.log (hi * S) := Real.log_le_log (by linarith) (by nlinarith)
      _ ≤ C * Real.log (hi * S) := le_mul_of_one_le_left (by linarith) val_fld_5610
      _ ≤ T := diff_on_diff_exists_lem_8

theorem core_arithmetic_le_lem_3448 {P Y ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hY : 0 ≤ Y) (hζ : 0 ≤ ζ) (h_le_hyp_6974 : n * ζ ≤ 1)
    (hP0 : 0 ≤ P) (hP : P ≤ Y * (1 + ζ)) : P ≤ 2 * Y ∧ P ^ n ≤ 3 * Y ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hζ1 : ζ ≤ 1 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h1 : (1 + ζ) ^ n ≤ Real.exp (n * ζ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ζ]) n
  have h2 : Real.exp (n * ζ) ≤ 3 := by
    calc Real.exp (n * ζ) ≤ Real.exp 1 := Real.exp_le_exp.mpr h_le_hyp_6974
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc P ^ n ≤ (Y * (1 + ζ)) ^ n := pow_le_pow_left₀ hP0 hP n
    _ = Y ^ n * (1 + ζ) ^ n := mul_pow _ _ _
    _ ≤ Y ^ n * 3 := by gcongr; exact h1.trans h2
    _ = 3 * Y ^ n := by ring

theorem log_le_lem_1072 {c C : ℕ} {S T hi : ℝ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C) (hT : 100 ≤ T)
    (h_step_hyp_23234 : (C : ℝ) ≤ T) (hTS : T ^ C ≤ S) (hhi : 1 ≤ hi) (h_le_hyp_12334 : Real.log hi ≤ T) (hS : 100 ≤ S) :
    100 ≤ T ^ 24 ∧ (T ^ 24) ^ 50 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 24 ∧
      ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ^ 1000 ≤ (hi * S) ^ C ∧ T ^ 24 ≤ S ∧
      Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 2 ∧ Real.log (T ^ 24) ≤ T ^ 2 ∧
      12 * (T ^ 24) ^ 20 ≤ (hi * S) ^ C := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_eq_zero_hyp_128 : 3000 * (c + 20) ≤ C := by nlinarith
  have h_le_hyp_2088 : 481 ≤ C := by nlinarith
  have hcR : (72 * (c : ℝ) + 1443) ≤ T := by
    have : 72 * c + 1443 ≤ C := by nlinarith
    exact le_trans (by exact_mod_cast this) h_step_hyp_23234
  have h_le_hyp_11254 : T ≤ T ^ 24 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_7976 : (1 : ℝ) ≤ T ^ 24 := one_le_pow₀ val_fld_5822
  have h_step_hyp_39702 : T ^ 24 ≤ S := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans hTS
  have h_poly_hyp_94 : 1 ≤ hi * S := by nlinarith
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
  have h_log_le_hyp_990 : Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) = 3 * (Real.log hi + ((c : ℝ) + 20) * (24 * Real.log T)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have h_eq_hyp_7112 : Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ (72 * (c : ℝ) + 1443) * T := by
    rw [h_log_le_hyp_990]
    have h0 : 0 ≤ Real.log T := Real.log_nonneg val_fld_5822
    have : ((c : ℝ) + 20) * (24 * Real.log T) ≤ ((c : ℝ) + 20) * (24 * T) := by gcongr
    nlinarith
  have h_step_hyp_26376 : (72 * (c : ℝ) + 1443) * T ≤ T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hcR val_fld_2864.le
  have val_fld_6406 : T ^ 2 ≤ T ^ 24 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  refine ⟨by linarith, ?_, by linarith, ?_, h_step_hyp_39702, by linarith, ?_, ?_⟩
  · calc (T ^ 24) ^ 50 ≤ (T ^ 24) ^ (3 * (c + 20)) := pow_le_pow_right₀ h_le_hyp_7976 (by omega)
      _ = ((T ^ 24) ^ (c + 20)) ^ 3 := by ring
      _ ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by gcongr; exact le_mul_of_one_le_left (by positivity) hhi
  · calc ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ^ 1000 ≤ ((hi * S ^ (c + 20)) ^ 3) ^ 1000 := by gcongr
      _ ≤ (((hi * S) ^ (c + 20)) ^ 3) ^ 1000 := by
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hhi (by omega)) (by positivity)
      _ = (hi * S) ^ (3000 * (c + 20)) := by ring
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ h_poly_hyp_94 h_eq_zero_hyp_128
  · rw [Real.log_pow]; push_cast
    calc 24 * Real.log T ≤ 24 * T := by linarith
      _ ≤ T * T := by nlinarith
      _ = T ^ 2 := by ring
  · calc 12 * (T ^ 24) ^ 20 ≤ T * (T ^ 24) ^ 20 := by gcongr; linarith
      _ = T ^ 481 := by ring
      _ ≤ T ^ C := pow_le_pow_right₀ val_fld_5822 h_le_hyp_2088
      _ ≤ S := hTS
      _ ≤ hi * S := le_mul_of_one_le_left (by linarith) hhi
      _ ≤ (hi * S) ^ C := le_self_pow₀ h_poly_hyp_94 (by omega)

theorem core_arithmetic_le_lem_1426 {T : ℝ} {j : ℕ} (hT : 100 ≤ T) (h_step_hyp_26426 : (j : ℝ) ≤ T) :
    ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) ≤ T ^ 5 ∧ 2 ≤ ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ ∧
      (((2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 : ℕ)) : ℝ) ≤ T ^ 10 ∧
      j ≤ 2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 ∧
      20 / (1 / (12 * T ^ 3)) * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) / 4 ≤ T ^ 24 ∧
      1 / (2 * (⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ : ℝ)) ≤
        1 / (12 * T ^ 3) / (50 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  set N : ℝ := ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) with h_step_hyp_57466
  have h_le_hyp_11796 : N = (4 * (j : ℝ) + 2) ^ 3 := by simp [h_step_hyp_57466]
  have h_le_hyp_6158 : (8 : ℝ) ≤ N := by
    rw [h_le_hyp_11796]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (4 * (j : ℝ) + 2) ^ 3 := by gcongr; linarith
  have val_fld_6406 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have val_fld_3076 : N ≤ T ^ 5 := by
    rw [h_le_hyp_11796]
    calc (4 * (j : ℝ) + 2) ^ 3 ≤ (5 * T) ^ 3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = 125 * T ^ 3 := by ring
      _ ≤ T ^ 2 * T ^ 3 := by gcongr; linarith
      _ = T ^ 5 := by ring
  have val_fld_5644 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ val_fld_5822
  set B : ℕ := ⌈300 * N * T ^ 3⌉₊ with h_step_hyp_21066
  have hB1 : 300 * N * T ^ 3 ≤ (B : ℝ) := Nat.le_ceil _
  have val_fld_2436 : (B : ℝ) ≤ 300 * N * T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_le_hyp_9856 : (2400 : ℝ) ≤ B := by
    calc (2400 : ℝ) = 300 * 8 * 1 := by norm_num
      _ ≤ 300 * N * T ^ 3 := by gcongr
      _ ≤ B := hB1
  refine ⟨val_fld_3076, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (2 : ℝ) ≤ B)
  · push_cast
    calc 2 * (B : ℝ) + 5 ≤ 2 * (300 * T ^ 5 * T ^ 3 + 1) + 5 := by
          have : 300 * N * T ^ 3 ≤ 300 * T ^ 5 * T ^ 3 := by gcongr
          linarith
      _ = 600 * T ^ 8 + 7 := by ring
      _ ≤ T ^ 2 * T ^ 8 := by
          have : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ val_fld_5822
          nlinarith
      _ = T ^ 10 := by ring
  · have : (j : ℝ) ≤ B := by
      calc (j : ℝ) ≤ T := h_step_hyp_26426
        _ ≤ 300 * 8 * T := by linarith
        _ ≤ 300 * N * T ^ 3 := by
            have : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
            gcongr
        _ ≤ B := hB1
    have : j ≤ B := by exact_mod_cast this
    omega
  · have hx : 20 / (1 / (12 * T ^ 3)) * N / 4 = 60 * T ^ 3 * N := by
      rw [div_div_eq_mul_div, div_one]; ring
    rw [hx]
    calc 60 * T ^ 3 * N ≤ 60 * T ^ 3 * T ^ 5 := by gcongr
      _ = 60 * T ^ 8 := by ring
      _ ≤ T ^ 16 * T ^ 8 := by
          have : (100 : ℝ) ≤ T ^ 16 := hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
          have : (0 : ℝ) ≤ T ^ 8 := by positivity
          nlinarith
      _ = T ^ 24 := by ring
  · rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith


theorem log_le_lem_280 {T : ℝ} {Y q n' : ℕ} (hT : 100 ≤ T) (h_step_hyp_43328 : (q : ℝ) ≤ Real.exp T)
    (hY : 1 ≤ (Y : ℝ)) (h_eq_hyp_4784 : Real.log (2 * Y) ≤ T) (hn' : (n' : ℝ) ≤ T ^ 10) :
    Real.log ((max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 : ℕ) : ℝ) ≤ T ^ 12 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_exp_le_hyp_136 : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have h_lt_hyp_424 : 2 * (Y : ℝ) ≤ Real.exp T := (Real.log_le_iff_le_exp (by positivity)).mp h_eq_hyp_4784
  have hs : (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 25 := by
    have h1 : (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 24 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ T ^ 24 := one_le_pow₀ val_fld_5822
    calc (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 24 + 1 := h1
      _ ≤ T ^ 24 * 2 := by linarith
      _ ≤ T ^ 24 * T := by gcongr; linarith
      _ = T ^ 25 := by ring
  have h_sum_hyp_338 : (⌈T ^ 24⌉₊ : ℝ) ≤ Real.exp (25 * T) := by
    calc (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 25 := hs
      _ ≤ Real.exp T ^ 25 := by gcongr; linarith
      _ = Real.exp (25 * T) := by rw [← Real.exp_nat_mul]; norm_num
  have hmax : max (q : ℝ) (8 * (2 * (Y : ℝ)) ^ n') ≤ Real.exp (T + T ^ 11) := by
    have h_le_hyp_8126 : (n' : ℝ) * T ≤ T ^ 11 := by
      calc (n' : ℝ) * T ≤ T ^ 10 * T := by gcongr
        _ = T ^ 11 := by ring
    apply max_le
    · refine h_step_hyp_43328.trans (Real.exp_le_exp.mpr ?_)
      have : (0 : ℝ) ≤ T ^ 11 := by positivity
      linarith
    · calc 8 * (2 * (Y : ℝ)) ^ n' ≤ Real.exp T * Real.exp T ^ n' := by
            gcongr; linarith
        _ = Real.exp (T + n' * T) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (T + T ^ 11) := by gcongr
  have hpos : (0 : ℝ) < ((max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 : ℕ) : ℝ) := by
    have h_le_hyp_11368 : 1 ≤ Y := by exact_mod_cast hY
    have hs0 : 0 < ⌈T ^ 24⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have : 0 < max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 :=
      Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _))
        (le_max_right _ _)) (pow_pos hs0 _)) (pow_pos hs0 _)
    exact_mod_cast this
  rw [Real.log_le_iff_le_exp hpos]
  push_cast
  calc max (q : ℝ) (8 * (2 * (Y : ℝ)) ^ n') * (⌈T ^ 24⌉₊ : ℝ) ^ 20 * (⌈T ^ 24⌉₊ : ℝ) ^ 40
      ≤ Real.exp (T + T ^ 11) * Real.exp (25 * T) ^ 20 * Real.exp (25 * T) ^ 40 := by gcongr
    _ = Real.exp (T + T ^ 11 + 1500 * T) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp (T ^ 12) := by
        apply Real.exp_le_exp.mpr
        have h_step_hyp_48100 : (100 : ℝ) ≤ T ^ 10 := hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
        have h_step_hyp_13094 : T ^ 11 = T ^ 10 * T := by ring
        have h12 : T ^ 12 = T * T ^ 11 := by ring
        have : 100 * T ≤ T ^ 11 := by rw [h_step_hyp_13094]; nlinarith
        have : 100 * T ^ 11 ≤ T * T ^ 11 := by gcongr
        nlinarith


theorem witt_subspace_le_lem_1008 {c C : ℕ} {T hi : ℝ} {N j : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hhi : 1 ≤ hi) (hN : (N : ℝ) ≤ T ^ 5) (h_step_hyp_26426 : (j : ℝ) ≤ T) :
    (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        hi * T ^ C ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 ≤ 1 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 + Real.sqrt (3 * j * (1 / (12 * T ^ 3))) ≤
        T⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hK : 4 + 40 / (1 / (12 * T ^ 3)) = 4 + 480 * T ^ 3 := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [hK]
  have val_fld_6406 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have val_fld_5644 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ val_fld_5822
  have h_card_le_hyp_196 : 4 + 480 * T ^ 3 ≤ T ^ 5 := by
    have : 10000 * T ^ 3 ≤ T ^ 2 * T ^ 3 := by gcongr
    have h5 : T ^ 5 = T ^ 2 * T ^ 3 := by ring
    linarith
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set w : ℝ := (T ^ 24) ^ c with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (one_le_pow₀ val_fld_5822)
  have core_arithmetic_exists_lem_718 : (T ^ 2) ^ c ≤ w := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num)) c
  have norm_le_lem_26 : (T ^ 24) ^ (c + 2) = w * T ^ 48 := by rw [hw, pow_add]; ring
  have h_step_hyp_37598 : (T ^ 24) ^ (c + 20) = w * T ^ 480 := by rw [hw, pow_add]; ring
  have hH : (4 + 480 * T ^ 3) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
      hi * (w ^ 2 * T ^ 722) := by
    rw [norm_le_lem_26]
    have h1 : (4 + 480 * T ^ 3) * (N * (hi * (w * T ^ 48)) * T ^ 12 * (T ^ 2) ^ c) ≤
        T ^ 5 * (T ^ 5 * (hi * (w * T ^ 48)) * T ^ 12 * w) := by gcongr
    have h3 : T ^ 5 * (T ^ 5 * (hi * (w * T ^ 48)) * T ^ 12 * w) = hi * (w ^ 2 * T ^ 70) := by ring
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ w ^ 2 := one_le_pow₀ hw1
    have h4 : hi * (w ^ 2 * T ^ 70) ≤ hi * (w ^ 2 * T ^ 720) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity))
        (by linarith)
    set Z : ℝ := hi * (w ^ 2 * T ^ 720) with IsConvexMeasureExistsPred82
    have val_fld_588 : 1 ≤ Z := by
      have : (1 : ℝ) ≤ T ^ 720 := one_le_pow₀ val_fld_5822
      calc (1 : ℝ) = 1 * (1 * 1) := by ring
        _ ≤ Z := by rw [IsConvexMeasureExistsPred82]; gcongr
    have h2 : 40 * (T ^ 24) ^ 30 ≤ Z * T := by
      have e1 : (T ^ 24) ^ 30 = T ^ 720 := by ring
      have e2 : Z * T = hi * w ^ 2 * T * T ^ 720 := by rw [IsConvexMeasureExistsPred82]; ring
      rw [e1, e2]
      gcongr
      calc (40 : ℝ) = 1 * 1 * 40 := by ring
        _ ≤ hi * w ^ 2 * T := by gcongr; linarith
    have h5 : hi * (w ^ 2 * T ^ 722) = Z * T * T := by rw [IsConvexMeasureExistsPred82]; ring
    rw [h5]
    have h7 : Z ≤ Z * T := le_mul_of_one_le_right (by linarith) val_fld_5822
    have h_dvd_hyp_98 : 2 * (Z * T) ≤ Z * T * T := by
      have : (0 : ℝ) ≤ Z * T := by positivity
      nlinarith
    linarith
  have h_eq_zero_hyp_128 : 48 * c + 722 ≤ C := by
    have : c ≤ (c + 1) ^ 2 := by nlinarith
    omega
  have h_mem_hyp_3222 : w ^ 2 * T ^ 722 = T ^ (48 * c + 722) := by rw [hw]; ring
  have hE : (4 + 480 * T ^ 3) * (10 * N / T ^ 24) + 40 / T ^ 24 ≤ 1 / (2 * T) := by
    have e1 : (4 + 480 * T ^ 3) * (10 * N / T ^ 24) + 40 / T ^ 24 = ((4 + 480 * T ^ 3) * (10 * N) + 40) / T ^ 24 := by
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (4 + 480 * T ^ 3) * (10 * N) ≤ T ^ 5 * (10 * T ^ 5) := by gcongr
    have h_step_hyp_48100 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
    have h2 : ((4 + 480 * T ^ 3) * (10 * N) + 40) * (2 * T) ≤ 100 * T ^ 11 := by
      have e : T ^ 5 * (10 * T ^ 5) = 10 * T ^ 10 := by ring
      have e' : T ^ 11 = T ^ 10 * T := by ring
      rw [e'] ; nlinarith
    have h3 : 100 * T ^ 11 ≤ 1 * T ^ 24 := by
      have e : 1 * T ^ 24 = T ^ 13 * T ^ 11 := by ring
      rw [e]; gcongr; exact hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
    linarith
  have hsq : Real.sqrt (3 * j * (1 / (12 * T ^ 3))) ≤ 1 / (2 * T) := by
    rw [show (1 / (2 * T)) = Real.sqrt ((1 / (2 * T)) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (12 * T ^ 3) = 12 * T * T ^ 2 := by ring
    rw [e]
    have : 3 * (j : ℝ) * (2 * T) ^ 2 = 12 * j * T ^ 2 := by ring
    rw [this]
    nlinarith
  have h_le_hyp_1738 : 1 / (2 * T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  refine ⟨?_, ?_, hE.trans h_le_hyp_1738, ?_⟩
  · refine hH.trans ?_
    rw [h_step_hyp_37598]
    have e : (hi * (w * T ^ 480)) ^ 3 = hi ^ 3 * (w ^ 3 * T ^ 1440) := by ring
    rw [e]
    have h1 : hi ≤ hi ^ 3 := le_self_pow₀ hhi (by norm_num)
    have h2 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
    have h3 : T ^ 722 ≤ T ^ 1440 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    gcongr
  · refine hH.trans ?_
    rw [h_mem_hyp_3222]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_eq_zero_hyp_128) (by linarith)
  · have : T⁻¹ = 1 / (2 * T) + 1 / (2 * T) := by field_simp; norm_num
    rw [this]
    linarith

end AnalyticZeroFree.CoreArithmeticNs2018
