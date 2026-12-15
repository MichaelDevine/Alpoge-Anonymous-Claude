module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

private theorem core_arithmetic_prop_of_log_lem_38 {c mvpolyPolyDef_574 : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (h_step_hyp_22396 : p * c ≤ mvpolyPolyDef_574) (hT : x ^ mvpolyPolyDef_574 ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (h_lt_hyp_1032 : 0 < η) (h_le_hyp_14512 : η ≤ x ^ (-(4 : ℝ)))
    (h_le_hyp_15186 : n * Real.log Y ≤ Θ) (h_mem_hyp_2814 : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    CoreArithmeticNs2884 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, h_le_hyp_15186, h_mem_hyp_2814, h_lt_hyp_1032, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (mvpolyPolyDef_574 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h_step_hyp_22396
      _ = x ^ mvpolyPolyDef_574 := Real.rpow_natCast x mvpolyPolyDef_574
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_le_hyp_7894 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at h_le_hyp_14512
    calc η ≤ (x ^ 4)⁻¹ := h_le_hyp_14512
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) h_le_hyp_7894
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem core_arithmetic_le_lem_74 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (CoreArithmeticNs2884 c h_step_hyp_44734 T h Y η n (L * (m + 1))) ∧
      (CoreArithmeticNs2884 c h_step_hyp_59700 T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (CoreArithmeticNs2884 c h_step_hyp_10988 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (CoreArithmeticNs2884 c h_step_hyp_47818 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈absAbsDef_14 C A₁ a * c⌉₊ + 1, fun mvpolyPolyDef_574 h_step_hyp_22396 B => ?_⟩
  by_cases val_fld_2606 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.val_fld_5984 val_fld_2606⟩
  obtain ⟨x₁, hx₁⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := log_le_lem_1054 (|B| + 2) ϑ val_fld_2606
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_hyp_1736 : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have h_step_hyp_8388 : 1 ≤ x := by linarith
  obtain ⟨f1, h_eq_hyp_8740, h_step_hyp_56090, h_step_hyp_59504, h_step_hyp_50096, -, -, -, -, -, -, -, h_step_hyp_3846, -, h_step_hyp_37364, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
  obtain ⟨core_arithmetic_le_lem_4034, h_step_hyp_62784, h_step_hyp_2596⟩ := hx₂ x hx2
  have h_le_hyp_11028 : absAbsDef_14 C A₁ a * c ≤ mvpolyPolyDef_574 := by
    have h1 : absAbsDef_14 C A₁ a * c ≤ (⌈absAbsDef_14 C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈absAbsDef_14 C A₁ a * c⌉₊ : ℝ) ≤ mvpolyPolyDef_574 := by exact_mod_cast le_trans (Nat.le_succ _) h_step_hyp_22396
    linarith
  have h_le_hyp_4262 : (1 : ℝ) ≤ mvpolyPolyDef_574 := by exact_mod_cast le_trans (Nat.le_add_left 1 _) h_step_hyp_22396
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have h_ne_zero_hyp_608 : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow h_step_hyp_8388 (by norm_num)
  have h_log_le_hyp_540 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg h_ne_zero_hyp_608 (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have h_coeff_nat_deg_eq_hyp_2 : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left h_log_le_hyp_540 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have h_step_hyp_59674 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left h_coeff_nat_deg_eq_hyp_2 (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := h_step_hyp_2596
  have h_ne_zero_hyp_872 : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) h_ne_zero_hyp_608) hp1) h_step_hyp_59674
  have h_nat_deg_eq_hyp_30 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_ne_zero_hyp_608
  have h_le_hyp_15186 : (n : ℝ) * Real.log Y ≤ x := by
    have h_le_hyp_4514 : 0 ≤ Real.log Y := Real.log_nonneg hW.prop_fld_12
    have h_eq_hyp_1020 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_le_fld_68 h_nat_deg_eq_hyp_30
    exact le_trans (mul_le_mul h0.inj_le_lem_42 h_eq_hyp_1020 h_le_hyp_4514 (Real.rpow_nonneg hx0 _)) h_step_hyp_59674
  have h_mem_hyp_2814 : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ mvpolyPolyDef_574 * Real.log (h * T) := le_mul_of_one_le_left hpos.le h_le_hyp_4262
      linarith [hW.log_le_fld_18]
  have h_step_hyp_47066 : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le h_step_hyp_47066 h0.prop_fld_2004
  have h_le_hyp_3008 : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ h_step_hyp_47066 h0.prop_fld_2004
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have core_arithmetic_eq_lem_23628 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.prop_fld_2204]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.combinatorics_graph_le_lem_680
    linarith
  have polynomial_rings_lt_lem_106 : a + 1 ≤ polynomial_rings_le_lem_12 a := by unfold polynomial_rings_le_lem_12; linarith [le_max_left a 4]
  have h_step_hyp_38414 : 6 ≤ polynomial_rings_le_lem_12 a := by unfold polynomial_rings_le_lem_12; linarith [le_max_right a 4]
  have h_le_hyp_10286 : h_step_hyp_44734 = x ^ polynomial_rings_le_lem_12 a := by rw [hw.val_fld_1622]; rfl
  have h_le_hyp_2356 : h_step_hyp_59700 = h_step_hyp_44734 ^ IsCoreArithmeticLePred110 C A₁ := by rw [hw.val_fld_104, hw.val_fld_1622]; rfl
  have h_le_hyp_2042 : h_step_hyp_10988 = h_step_hyp_59700 ^ IsCoreArithmeticLePred110 C A₁ := by rw [hw.val_fld_3068, hw.val_fld_104]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ IsCoreArithmeticLePred110 C A₁ := by unfold IsCoreArithmeticLePred110; omega
  have hK2 : 2 ≤ IsCoreArithmeticLePred110 C A₁ := by unfold IsCoreArithmeticLePred110; omega
  have h_le_hyp_6264 : 100 ≤ h_step_hyp_44734 := by linarith
  have h_le_hyp_3220 : 0 ≤ h_step_hyp_44734 := by linarith
  have h_le_hyp_3948 : x ^ a ≤ h_step_hyp_44734 := by
    rw [h_le_hyp_10286]; exact Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith)
  have h_le_hyp_3436 : x ^ a * x ≤ h_step_hyp_44734 := by
    rw [h_le_hyp_10286, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 polynomial_rings_lt_lem_106
  have val_fld_4070 : (N₀ : ℝ) ≤ h_step_hyp_44734 ^ 26 := by
    have hN : N₀ = ⌈h_step_hyp_44734 ^ 25⌉₊ := by rw [hw.prod_mem_fld, hw.val_fld_1622]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg h_le_hyp_3220 25)
    have hp : 1 ≤ h_step_hyp_44734 ^ 25 := one_le_pow₀ (by linarith)
    have h_le_hyp_11280 := mul_le_mul_of_nonneg_left h_le_hyp_6264 (by linarith : (0 : ℝ) ≤ h_step_hyp_44734 ^ 25)
    have h_step_hyp_31432 : h_step_hyp_44734 ^ 26 = h_step_hyp_44734 ^ 25 * h_step_hyp_44734 := pow_succ h_step_hyp_44734 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ h_step_hyp_44734 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.prop_fld_498]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have h_step_hyp_34548 : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow h_step_hyp_8388 (by linarith [h0.prop_fld_120])
    have hy : x ^ A₁ ≤ h_step_hyp_44734 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (polynomial_rings_le_lem_12 a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ polynomial_rings_le_lem_12 a - 1) h_ne_zero_hyp_1368,
                (by ring : polynomial_rings_le_lem_12 a * ⌈A₁⌉₊ = (polynomial_rings_le_lem_12 a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ polynomial_rings_le_lem_12 a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = h_step_hyp_44734 ^ ⌈A₁⌉₊ := by rw [h_le_hyp_10286]
    have hy2 : (x ^ A₁) ^ 2 ≤ (h_step_hyp_44734 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (h_step_hyp_44734 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have h_le_hyp_11280 := mul_le_mul_of_nonneg_left h_le_hyp_6264 hP0
    have h_le_hyp_7596 : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : h_step_hyp_44734 ^ (2 * ⌈A₁⌉₊ + 1) = (h_step_hyp_44734 ^ ⌈A₁⌉₊) ^ 2 * h_step_hyp_44734 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ h_step_hyp_44734 :=
    le_trans (mul_le_mul h0.prop_fld_1106 hr (by positivity) (Real.rpow_nonneg hx0 _)) h_le_hyp_3436
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ h_step_hyp_59700 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ h_step_hyp_44734 * h_step_hyp_44734 ^ 26 * h_step_hyp_44734 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr val_fld_4070 (by positivity) h_le_hyp_3220) hκ (by positivity)
            (mul_nonneg h_le_hyp_3220 (pow_nonneg h_le_hyp_3220 _))
      _ = h_step_hyp_44734 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ h_step_hyp_44734 ^ IsCoreArithmeticLePred110 C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = h_step_hyp_59700 := h_le_hyp_2356.symm
  have h_le_hyp_11928 : 1 ≤ h_step_hyp_59700 := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_step_hyp_10988 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_step_hyp_59700 * h_step_hyp_59700 :=
          mul_le_mul hM2 (hr.trans (f1.trans h_eq_hyp_8740)) (by positivity) (by linarith)
      _ = h_step_hyp_59700 ^ 2 := by ring
      _ ≤ h_step_hyp_59700 ^ IsCoreArithmeticLePred110 C A₁ := pow_le_pow_right₀ h_le_hyp_11928 hK2
      _ = h_step_hyp_10988 := h_le_hyp_2042.symm
  have hP : h_step_hyp_47818 ≤ x ^ absAbsDef_14 C A₁ a := h_step_hyp_50096
  have h_le_hyp_4440 : η⁻¹ ≤ h_step_hyp_44734 := h_le_hyp_3008.trans h_le_hyp_3948
  have h_supp_mem_hyp_6 : x ≤ h_step_hyp_59700 := f1.trans h_eq_hyp_8740
  have hx3 : x ≤ h_step_hyp_10988 := h_supp_mem_hyp_6.trans h_step_hyp_56090
  have h_le_hyp_7894 : x ≤ h_step_hyp_47818 := hx3.trans h_step_hyp_59504
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine core_arithmetic_prop_of_log_lem_38 h_le_hyp_1736 f1 (h_eq_hyp_8740.trans (h_step_hyp_56090.trans (h_step_hyp_59504.trans hP))) h_le_hyp_11028 hW.artin_galois_le_lem_1846 ?_ h_le_hyp_4440 h_lt_hyp_1032
      h0.prop_fld_1322 (h_le_hyp_15186.trans f1) (h_mem_hyp_2814.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.prop_fld_1106 hm (by positivity) (Real.rpow_nonneg hx0 _)) h_le_hyp_3436
  · exact core_arithmetic_prop_of_log_lem_38 h_le_hyp_1736 h_supp_mem_hyp_6 (h_step_hyp_56090.trans (h_step_hyp_59504.trans hP)) h_le_hyp_11028 hW.artin_galois_le_lem_1846 (by exact_mod_cast hM2)
      (h_le_hyp_4440.trans h_eq_hyp_8740) h_lt_hyp_1032 h0.prop_fld_1322 (h_le_hyp_15186.trans h_supp_mem_hyp_6) (h_mem_hyp_2814.trans h_supp_mem_hyp_6) hn2
  · exact core_arithmetic_prop_of_log_lem_38 h_le_hyp_1736 hx3 (h_step_hyp_59504.trans hP) h_le_hyp_11028 hW.artin_galois_le_lem_1846 (by exact_mod_cast hM3)
      (h_le_hyp_4440.trans (h_eq_hyp_8740.trans h_step_hyp_56090)) h_lt_hyp_1032 h0.prop_fld_1322 (h_le_hyp_15186.trans hx3) (h_mem_hyp_2814.trans hx3) hn2
  · exact core_arithmetic_prop_of_log_lem_38 h_le_hyp_1736 h_le_hyp_7894 hP h_le_hyp_11028 hW.artin_galois_le_lem_1846 h_step_hyp_3846
      (h_le_hyp_4440.trans (h_eq_hyp_8740.trans (h_step_hyp_56090.trans h_step_hyp_59504))) h_lt_hyp_1032 h0.prop_fld_1322 (h_le_hyp_15186.trans h_le_hyp_7894) (h_mem_hyp_2814.trans h_le_hyp_7894) hn2

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
