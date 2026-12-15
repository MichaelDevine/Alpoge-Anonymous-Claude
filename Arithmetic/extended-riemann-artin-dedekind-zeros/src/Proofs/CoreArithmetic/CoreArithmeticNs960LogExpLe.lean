module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900.CoreArithmeticNs960

theorem log_exp_le_lem_130 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem core_arithmetic_le_lem_244 (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem exp_le_of_log_prime_lem {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem exp_le_of_log_lem {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem convex_measure_le_lem_2342 {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900.CoreArithmeticNs960

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

set_option maxHeartbeats 800000 in
open CoreArithmeticNs960 in
theorem core_arithmetic_le_lem_5536 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun mvpolyPolyDef_574 h_step_hyp_22396 B => ?_⟩
  by_cases val_fld_2606 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.val_fld_5984 val_fld_2606⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := log_le_lem_1054 (D + 2 * K' + 4) ϑ val_fld_2606
  obtain ⟨x₃, hx₃⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨val_fld_2546, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, h_le_hyp_7764, h_eq_hyp_1426, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 W
  have hx1 : 1 ≤ x := h0.prop_fld_146
  have hx0 : 0 < x := by linarith
  have val_fld_5610 : 1 ≤ C := h0.prop_fld_1250
  have hA₁ : 20 ≤ A₁ := h0.prop_fld_120
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h_le_hyp_13040 : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have val_fld_1682 : 1 ≤ Real.log x := by linarith
  have h_ne_zero_hyp_608 : 0 < Real.log x := by linarith
  have h_log_eq_hyp_6 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_log_lt_hyp_34 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_le_hyp_838 : 0 < Real.log 2 := by linarith
  have h_le_hyp_6828 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 val_fld_2606.le
  have hn : x ^ ϑ ≤ n := h0.prop_fld_2204
  have hn1 : (1 : ℝ) ≤ n := h_le_hyp_6828.trans hn
  have h_ideal_norm_ideal_ne_zero_hyp_6 : K' * Real.log x ≤ n * Real.log 2 := by
    have h_le_hyp_9492 : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ val_fld_1682 (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left h_le_hyp_9492 (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h_le_hyp_11368 : 1 ≤ Y := hW.prop_fld_12
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have val_fld_5822 : 1 ≤ T := (one_le_pow₀ hx1).trans hW.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hW.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_log_le_hyp_808 : 0 ≤ Real.log Y := Real.log_nonneg h_le_hyp_11368
  have h_log_hyp_74 : Real.log Y ≤ B * Real.log x := hW.log_le_fld_68
  have h_coeff_nat_deg_eq_hyp_2 : 0 ≤ B * Real.log x := h_log_le_hyp_808.trans h_log_hyp_74
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right h_ne_zero_hyp_608).mp h_coeff_nat_deg_eq_hyp_2
  have h_log_le_hyp_346 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_le_hyp_4734
  have h_abs_le_hyp_222 : (1 : ℝ) ≤ mvpolyPolyDef_574 := by exact_mod_cast h_step_hyp_22396
  have h_log_hyp_250 : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.log_le_fld_18
    have h2 : 1 * Real.log (h * T) ≤ mvpolyPolyDef_574 * Real.log (h * T) := mul_le_mul_of_nonneg_right h_abs_le_hyp_222 h_log_le_hyp_346
    linarith
  have h_log_height_hyp_12 : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
    linarith
  have h_diff_on_diff_hyp_14 : Y ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem h_mem_hyp_2608 h_log_hyp_74
  have h_exp_le_hyp_58 : h * T ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem (by linarith) h_log_hyp_250
  have h_step_hyp_45116 : T ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem val_fld_2864 h_log_height_hyp_12
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have h_le_hyp_792 : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) h_coeff_nat_deg_eq_hyp_2
  have h_le_hyp_5072 : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_ne_zero_hyp_608.le
  have h_le_hyp_8358 : (combinatoricsGraphDef_634 C : ℝ) * n + 7 * n ≤ side := by
    have := h_eq_hyp_1426
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have h_norm_le_hyp_30 : combinatoricsGraphDef_634 C * n + 7 * n ≤ side := by
    have : ((combinatoricsGraphDef_634 C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = combinatoricsGraphDef_634 C * n := ⟨_, rfl⟩
  rw [← hP] at h_norm_le_hyp_30
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.val_fld_956, ← hP]; omega
  have h_le_hyp_6242 : e₁ ≤ side := by omega
  have h_le_hyp_5662 : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have h_eq_hyp_5412 : (e₁ : ℝ) + combinatoricsGraphDef_634 C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have h_le_hyp_10840 : (side : ℝ) / 2 ≤ e₁ := by
    have := h_eq_hyp_1426
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have h_log_le_hyp_180 : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.log_le_fld_30
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg val_fld_5610)]
      exact le_mul_of_one_le_right (Real.log_nonneg val_fld_5610) val_fld_1682
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_608.le
    have matrix_linear_eq_lem_9940 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_608.le
    have matrix_linear_eq_lem_662 : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (by positivity)
    have matrix_linear_eq_lem_8308 : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have h_log_le_hyp_832 : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have h_le_hyp_11692 : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul h_le_hyp_11692 h_le_hyp_11692 (by linarith) (by linarith)
    have core_arithmetic_le_lem_4728 : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq h_log_le_hyp_838.le
    have core_arithmetic_le_lem_2850 : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h_log_eq_hyp_6.le (by positivity)
    have core_arithmetic_le_lem_3670 : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have h_log_le_hyp_200 : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right h_log_le_hyp_832 h_ne_zero_hyp_608.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have h_eq_hyp_5226 : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 h_le_hyp_792
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left h_log_le_hyp_200 (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right h_log_le_hyp_180 h_log_le_hyp_838.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) h_log_le_hyp_838.le
    linarith
  have h_le_hyp_6760 : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg val_fld_5610) (mul_nonneg (by linarith) h_ne_zero_hyp_608.le))
  have h_le_hyp_15418 : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) h_coeff_nat_deg_eq_hyp_2
  have h_step_hyp_31808 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [log_exp_le_lem_130]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (exp_le_of_log_prime_lem h_mem_hyp_2608.le h_diff_on_diff_hyp_14 _) (exp_le_of_log_prime_lem (by linarith) h_exp_le_hyp_58 _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have h_exists_hyp_418 : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le val_fld_5610 this
  have h_log_le_hyp_642 : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← h_log_le_hyp_642, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := h_le_hyp_7764
  have h_finrank_hyp_52 : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [h_exists_hyp_418, log_exp_le_lem_130]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (exp_le_of_log_prime_lem (by linarith) hwe _) (exp_le_of_log_prime_lem val_fld_2864.le h_step_hyp_45116 _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have h_ne_zero_hyp_2010 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [log_exp_le_lem_130]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := exp_le_of_log_prime_lem val_fld_2864.le h_step_hyp_45116 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have core_arithmetic_eq_lem_23628 : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_244 r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) h_finrank_hyp_52
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have h_mem_hyp_1704 : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ val_fld_5610 hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) h_mem_hyp_1704 n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.prop_fld_498, ackermannBound]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have h_lt_hyp_1972 : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast h_finrank_hyp_52
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have h_log_hyp_370 : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log h_lt_hyp_1972 hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have h_step_hyp_47216 : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have mvpoly_poly_tot_deg_le_lem_206 : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right h_step_hyp_47216 (by linarith)
      rw [log_exp_le_lem_130, Real.rpow_def_of_pos h_lt_hyp_1972]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right h_log_hyp_370 (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [log_exp_le_lem_130]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := exp_le_of_log_prime_lem val_fld_2864.le h_step_hyp_45116 _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have core_arithmetic_eq_lem_23628 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, combinatoricsGraphDef_634, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h_le_hyp_4560 : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have h_step_hyp_62208 : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast h_le_hyp_5662
    linarith
  have h_le_hyp_11914 : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.prop_fld_1322
  have h_le_hyp_6070 : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply convex_measure_le_lem_2342 (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right h_le_hyp_4560.le (by linarith)
    linarith
  have h_step_hyp_33804 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply convex_measure_le_lem_2342 (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right h_step_hyp_62208.le (by linarith)
    linarith
  refine ⟨h_step_hyp_31808.trans (pow_le_pow_right₀ (by norm_num) h_le_hyp_6242), h_le_hyp_6070, by omega, h4,
    h_step_hyp_31808.trans (pow_le_pow_right₀ (by norm_num) h_le_hyp_5662), core_arithmetic_eq_lem_23628, h7, ?_, h_step_hyp_33804⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_11368 (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := h_step_hyp_31808

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
