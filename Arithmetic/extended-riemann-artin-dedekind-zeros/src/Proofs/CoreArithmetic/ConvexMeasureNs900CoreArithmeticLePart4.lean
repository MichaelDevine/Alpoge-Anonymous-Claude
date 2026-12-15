module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

theorem core_arithmetic_le_lem_4900 {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem core_arithmetic_le_lem_3314 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun mvpolyPolyDef_574 h_step_hyp_22396 B => ?_⟩
  by_cases val_fld_2606 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.val_fld_5984 val_fld_2606⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (combinatoricsGraphDef_634 C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := log_le_lem_1054 K ϑ val_fld_2606
  refine ⟨x₀, fun x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨h_le_hyp_4506, h_le_hyp_832, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have h_step_hyp_10134 : (0 : ℝ) ≤ combinatoricsGraphDef_634 C := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have val_fld_1682 : 1 ≤ Real.log x := le_trans hK1 h_le_hyp_832
  have hx1 : 1 ≤ x := h0.prop_fld_146
  have h_le_hyp_9492 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ val_fld_1682 (by norm_num)
  have h_log_le_hyp_540 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ val_fld_1682 (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans h_le_hyp_4506 h0.prop_fld_2204
  have h_log_le_hyp_122 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left h_le_hyp_9492 (by linarith)) hn_ge
  have h_step_hyp_28616 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.artin_galois_le_lem_1846
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hW.prop_fld_1688
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_4734 : 1 ≤ h * T := by nlinarith
  have h_le_hyp_9990 : 0 < h * T := by linarith
  have h_log_hyp_176 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_le_hyp_4734
  have h_norm_hyp_30 : Real.log T ≤ Real.log (h * T) := Real.log_le_log val_fld_2864 (by nlinarith)
  have h_abs_le_hyp_222 : (c : ℝ) + 10 ≤ mvpolyPolyDef_574 := by exact_mod_cast h_step_hyp_22396
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (mvpolyPolyDef_574 : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.log_le_fld_18
  have h_coeff_nat_deg_eq_hyp_2 : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have h_log_eq_hyp_6 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_hyp_48100 : (10 : ℝ) * Real.log (h * T) ≤ mvpolyPolyDef_574 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_hyp_176
  have hcc : (c : ℝ) * Real.log (h * T) ≤ mvpolyPolyDef_574 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_hyp_176
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have h_ne_zero_hyp_2010 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos val_fld_2864 _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_eq_hyp_1426 : 3 ≤ combinatoricsGraphDef_634 C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have h_log_le_hyp_428 : (combinatoricsGraphDef_634 C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at h_le_hyp_832; linarith
  have h_eq_hyp_6764 : ((combinatoricsGraphDef_634 C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right h_log_le_hyp_428 core_arithmetic_le_lem_1142
    have hs := h0.log_le_fld_30
    linarith
  have h_dvd_hyp_62 : combinatoricsGraphDef_634 C * n + 6 * n ≤ side := by
    have : ((combinatoricsGraphDef_634 C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ combinatoricsGraphDef_634 C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + combinatoricsGraphDef_634 C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.val_fld_956
    have h3 := hw.val_fld_5354
    have h4 := hw.val_fld_2374
    have h5 := hw.val_fld_1630
    generalize combinatoricsGraphDef_634 C * n = p at h2 h_dvd_hyp_62 hnp ⊢
    omega
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608⟩ := key
  have h_le_hyp_8948 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have h_dvd_hyp_98 : ((e₃ + 6 * n + combinatoricsGraphDef_634 C * n : ℕ) : ℝ) = side := by rw [core_arithmetic_eq_lem_17608]
    push_cast at h_dvd_hyp_98
    have hs := h0.log_le_fld_30
    linarith
  have h_le_hyp_11368 : 1 ≤ Y := hW.prop_fld_12
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have h_le_hyp_4514 : 0 ≤ Real.log Y := Real.log_nonneg h_le_hyp_11368
  have h_eq_hyp_1020 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_le_fld_68 h_coeff_nat_deg_eq_hyp_2
  have core_arithmetic_eq_lem_23628 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos h_mem_hyp_2608 _) (pow_pos h_le_hyp_9990 _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos h_mem_hyp_2608 _).ne' (pow_pos h_le_hyp_9990 _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at h_le_hyp_832; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have h_log_abs_le_hyp_16 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have h_log_abs_le_hyp_26 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have polynomial_rings_le_lem_1128 : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right h_log_abs_le_hyp_26 core_arithmetic_le_lem_1142
    have polynomial_rings_le_lem_1056 : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6.le he0
    have polynomial_rings_exists_lem_148 : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 h_log_abs_le_hyp_16
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left h_eq_hyp_1020 (by linarith)
    linarith
  have h_eq_hyp_32 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ core_arithmetic_eq_lem_23628
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_11368 (by omega)) (pow_nonneg h_le_hyp_9990.le _)
  exact ⟨core_arithmetic_le_lem_4900 linear_recurrence_eq_lem_486 h_ne_zero_hyp_2010, core_arithmetic_le_lem_4900 linear_recurrence_eq_lem_500 h_ne_zero_hyp_2010, core_arithmetic_le_lem_4900 linear_recurrence_eq_lem_320 h_ne_zero_hyp_2010,
    core_arithmetic_le_lem_4900 linear_recurrence_eq_lem_844 h_ne_zero_hyp_2010, core_arithmetic_le_lem_4900 linear_recurrence_eq_lem_372 h_ne_zero_hyp_2010, core_arithmetic_eq_lem_23628, core_arithmetic_le_of_matrix_zmod_lem,
    core_arithmetic_le_lem_4900 core_arithmetic_eq_lem_21820 h_ne_zero_hyp_2010, h_eq_hyp_32⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
