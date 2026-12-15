module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_lem_5272 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + h_step_hyp_10988 ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + h_step_hyp_10988 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * absAbsDef_14 C A₁ a⌉₊, fun mvpolyPolyDef_574 h_step_hyp_22396 B => ⟨max x₀ 100, fun x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h_le_hyp_9864, h_le_hyp_9236, -, h_le_hyp_7014, -, hN', h_ne_zero_hyp_1820, hM, h_step_hyp_57970, hn1, -, -, h_le_hyp_10594, h_eq_hyp_6460, h_step_hyp_23842⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ absAbsDef_14 C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 h_ne_zero_hyp_1820
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.prop_fld_146
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have h_le_hyp_6778 : (100 : ℝ) ≤ P := h_le_hyp_1736.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have h_mem_hyp_1110 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    h_le_hyp_6778.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have val_fld_5822 : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hW.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  have h_step_hyp_50318 : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * absAbsDef_14 C A₁ a ≤ (mvpolyPolyDef_574 : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * absAbsDef_14 C A₁ a ≤ mvpolyPolyDef_574 :=
        (Nat.le_ceil _).trans (by exact_mod_cast h_step_hyp_22396)
      linarith
    have deriv_coeff_nat_deg_le_lem_6 := core_arithmetic_le_lem_656 hW.artin_galois_le_lem_1846 hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert deriv_coeff_nat_deg_le_lem_6 using 2
    push_cast
    ring
  have h_le_hyp_13692 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have val_fld_6406 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have h_eq_hyp_7050 : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have h_le_hyp_6150 : P ^ 10 ≤ T := h_step_hyp_50318.trans hT
  have h_log_le_hyp_998 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_hyp_282 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_padic_val_le_hyp_2 : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.combinatorics_graph_le_lem_680
  have hm : (m : ℝ) ≤ x := hmn.trans h_padic_val_le_hyp_2
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have h_sqrt_le_hyp_68 : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_998.le
  have polynomial_rings_eq_lem_5442 : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_hyp_282).trans h_step_hyp_57970
  have val_fld_5594 : (0 : ℝ) ≤ C := by linarith [h0.prop_fld_1250]
  have h_le_hyp_1434 : C ≤ P := h_eq_hyp_6460.trans hxP
  have h_le_hyp_11282 : (N' : ℝ) ≤ P := hN'.trans h5
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.val_fld_5984.le).trans h0.prop_fld_2204
  have hE : E ≤ x ^ 3 := hW.submodule_le_lem_128.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_padic_val_le_hyp_2 3)
  have h_step_hyp_22430 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_hyp_9386 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have h_step_hyp_41286 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have h_dvd_hyp_98 : 8 * P ^ 5 ≤ P ^ 10 := by
    have h_step_hyp_6076 := h_mem_hyp_1110 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have h_det_le_hyp : C * (N' : ℝ) ≤ P * P := mul_le_mul h_le_hyp_1434 h_le_hyp_11282 (Nat.cast_nonneg _) hP0
  have h_le_hyp_13326 : 0 ≤ h_step_hyp_10988 := by linarith
  have h_le_hyp_15294 : 0 ≤ h_step_hyp_10988 ^ C := Real.rpow_nonneg h_le_hyp_13326 C
  have h_le_hyp_11280 : 100 + h_step_hyp_10988 ^ C ≤ P + P := add_le_add h_le_hyp_6778 (h_le_hyp_9236.trans h5)
  have core_arithmetic_eq_lem_23628 : C * N' * (100 + h_step_hyp_10988 ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + h_step_hyp_10988 ^ C) ≤ P * P * (P + P) :=
          mul_le_mul h_det_le_hyp h_le_hyp_11280 (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have h_le_hyp_1162 : 0 ≤ C * (N' : ℝ) * (100 + h_step_hyp_10988 ^ C) :=
    mul_nonneg (mul_nonneg val_fld_5594 (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h_le_hyp_9864.trans (h3.trans (h4.trans h5))).trans (h_eq_hyp_7050.trans h_step_hyp_50318)
  · exact h_le_hyp_11282.trans (h_eq_hyp_7050.trans h_step_hyp_50318)
  · exact h_ne_zero_hyp_1820.trans (h_eq_hyp_7050.trans h_le_hyp_6150)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm polynomial_rings_eq_lem_5442 h_sqrt_le_hyp_68 hx0
      linarith
    have h_le_hyp_2192 : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have core_arithmetic_prop_lem_2620 : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) h_le_hyp_2192
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (h_step_hyp_41286 3) (by norm_num)) h_le_hyp_2192 (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 infPlaceFinPlaceDiscrDef
      _ = h * T / 4 := by ring
  · have h_step_hyp_17672 : ε * n ≤ 1 := by
      have hε := hW.card_le_lem_534
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.prop_fld_312
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have polynomial_rings_eq_lem_1442 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.prop_fld_312 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have det_eq_lem_132 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h_sqrt_le_hyp_68 polynomial_rings_eq_lem_5442 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul h_step_hyp_17672 det_eq_lem_132 (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have h_le_hyp_7790 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_padic_val_le_hyp_2 2
    have h_le_hyp_3494 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.prop_fld_590, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_le_hyp_10594 val_fld_5594
          _ = 4 * C / cp := by ring
          _ ≤ x := h_step_hyp_23842
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc h_le_hyp_3494).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm polynomial_rings_eq_lem_5442 h_sqrt_le_hyp_68 hx0
      linarith
    have h_step_hyp_31060 : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB h_ne_zero_hyp_1368
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (h_step_hyp_41286 4) (by norm_num)) (by positivity) hP0
      have witt_subspace_eq_lem_2272 : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [h_mem_hyp_1110 5 (by norm_num)]
      exact s1.trans (s2.trans witt_subspace_eq_lem_2272)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_step_hyp_31060 infPlaceFinPlaceDiscrDef
  · have h_ne_zero_hyp_630 : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [h_mem_hyp_1110 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact core_arithmetic_eq_lem_23628.trans (h_ne_zero_hyp_630.trans (h_step_hyp_50318.trans h_le_hyp_13692))
  · have h_eq_hyp_1636 : (300 : ℝ) ≤ P ^ 3 := by
      have h_eq_hyp_9622 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_hyp_6778 3
      norm_num at h_eq_hyp_9622
      linarith
    have core_arithmetic_prop_lem_2620 : 10 * (C * N' * (100 + h_step_hyp_10988 ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + h_step_hyp_10988 ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + h_step_hyp_10988 ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul h_ne_zero_hyp_1820 core_arithmetic_prop_lem_2620 (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_mem_hyp_1110 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (h_step_hyp_50318.trans h_le_hyp_13692)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul h_ne_zero_hyp_1820 h_det_le_hyp (mul_nonneg val_fld_5594 (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 h_le_hyp_1434 val_fld_5594 (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_mem_hyp_1110 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := h_step_hyp_50318.trans val_fld_6406
    have h_step_hyp_45116 : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub val_fld_2864, Real.rpow_one]
    rw [h_step_hyp_45116]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum val_fld_2864.le

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
