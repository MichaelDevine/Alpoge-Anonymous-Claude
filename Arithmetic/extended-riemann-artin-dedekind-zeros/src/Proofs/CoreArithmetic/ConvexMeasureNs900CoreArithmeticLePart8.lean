module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

namespace CoreArithmeticNs1440

theorem core_arithmetic_le_lem_1494 {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem core_arithmetic_le_lem_70 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem exp_le_of_log_lem_10 {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have diff_on_diff_exists_lem_8 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, diff_on_diff_exists_lem_8, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 h_le_hyp_6070
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end CoreArithmeticNs1440

theorem core_arithmetic_le_lem_5548 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (h_step_hyp_44734 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ h_step_hyp_44734) ∧
      (C ≤ h_step_hyp_59700) ∧
      ((x ^ (-A₁))⁻¹ ≤ h_step_hyp_59700) ∧
      (side * Real.log 2 ≤ h_step_hyp_59700) ∧
      (h_step_hyp_44734 ^ C * (N₀ * κ : ℕ) ≤ h_step_hyp_59700) ∧
      (Real.exp (-(k₀ * η)) ≤ h_step_hyp_10988) ∧
      (h_step_hyp_10988 ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ h_step_hyp_10988) ∧
      (h_step_hyp_59700 ^ C ≤ h_step_hyp_10988) ∧
      (Real.exp (-(k₀ * η)) ≤ h_step_hyp_47818) ∧
      (eq₂ * Real.log 2 ≤ h_step_hyp_47818) ∧
      (h_step_hyp_10988 ^ C * N' ≤ h_step_hyp_47818) ∧
      ((10 * (h_step_hyp_10988 ^ C * N') + h_step_hyp_47818 ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun mvpolyPolyDef_574 _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h_step_hyp_38378, h12, h23, complex_analytic_lt_lem_12, -, h_ne_zero_hyp_710, -, h_le_hyp_2576, -, -, -, -, -, h_step_hyp_57970, -, -, -, -, h_eq_hyp_6460, -⟩ :=
    hx₀ x hx0 η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
  have hxpos : 0 < x := by linarith
  have h_exp_card_le_hyp_4 : 100 ≤ h_step_hyp_44734 := h_le_hyp_1736.trans h_step_hyp_38378
  have h_step_hyp_33140 : 100 ≤ h_step_hyp_59700 := h_exp_card_le_hyp_4.trans h12
  have h_step_hyp_4396 : 100 ≤ h_step_hyp_10988 := h_step_hyp_33140.trans h23
  have h_lt_hyp_2228 : 0 < h_step_hyp_44734 := by linarith
  have h_lt_hyp_1272 : 0 < h_step_hyp_10988 := by linarith
  have hA₁ : 20 ≤ A₁ := h0.prop_fld_120
  have hC : 1 ≤ C := h0.prop_fld_1250
  have hK : C + 2 * A₁ + 30 ≤ (IsCoreArithmeticLePred110 C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [IsCoreArithmeticLePred110]
    push_cast
    linarith
  have e2 : h_step_hyp_59700 = h_step_hyp_44734 ^ IsCoreArithmeticLePred110 C A₁ := by rw [hw.val_fld_104, hw.val_fld_1622, coreArithmeticDef_2648]
  have matrix_linear_eq_lem_9940 : h_step_hyp_10988 = h_step_hyp_59700 ^ IsCoreArithmeticLePred110 C A₁ := by rw [hw.val_fld_3068, hw.val_fld_104, coreArithmeticDef_1682]
  have matrix_linear_eq_lem_662 : h_step_hyp_47818 = h_step_hyp_10988 ^ (30 * IsCoreArithmeticLePred110 C A₁) := by rw [hw.val_fld_1338, hw.val_fld_3068, coreArithmeticDef_2244]
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_lt_hyp_34 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_log_le_hyp_968 : (side : ℝ) * Real.log 2 ≤ h_step_hyp_44734 := by
    have := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have h_le_hyp_8660 : eq₂ ≤ side := by rw [hw.val_fld_5354]; exact (Nat.sub_le _ _).trans heq
  have mvpoly_poly_supp_mem_lem_114 : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ h_step_hyp_44734 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h_log_lt_hyp_34).trans h_log_le_hyp_968
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have h_le_hyp_14692 : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.prop_fld_498, ackermannBound, hy]
    exact Nat.le_ceil _
  have h_le_hyp_3310 : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.prop_fld_498, ackermannBound, hy]
    exact CoreArithmeticNs1440.core_arithmetic_le_lem_70 (by nlinarith)
  have h_le_hyp_5368 : h_step_hyp_44734 ^ 25 ≤ N₀ := by
    rw [hw.prod_mem_fld, polynomial_rings_ne_zero_lem_12, ← hw.val_fld_1622]
    exact Nat.le_ceil _
  have h_le_hyp_6590 : 1 ≤ h_step_hyp_44734 ^ 25 := one_le_pow₀ (by linarith)
  have h_le_hyp_7460 : (N₀ : ℝ) ≤ 2 * h_step_hyp_44734 ^ 25 := by
    rw [hw.prod_mem_fld, polynomial_rings_ne_zero_lem_12, ← hw.val_fld_1622]
    exact CoreArithmeticNs1440.core_arithmetic_le_lem_70 h_le_hyp_6590
  have h_le_hyp_2326 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_2576
  have h_eq_hyp_774 : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have h_le_hyp_13404 : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_eq_hyp_774]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_le_hyp_11090 : h_step_hyp_44734 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_eq_hyp_774]
    exact h_le_hyp_5368.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_2326)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ h_step_hyp_59700 := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.prop_fld_2004
  have h_le_hyp_6070 : η ≤ 1 :=
    h0.prop_fld_1322.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have matrix_linear_eq_lem_5150 : Real.exp (-(k₀ * η)) ≤ h_step_hyp_10988 := by
    have := CoreArithmeticNs1440.exp_le_of_log_lem_10 (by linarith) hη h_le_hyp_6070 hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ h_step_hyp_44734 ^ A₁ := Real.rpow_le_rpow hxpos.le h_step_hyp_38378 (by linarith)
  have h_step_hyp_61118 : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have core_arithmetic_eq_lem_15176 : 0 ≤ h_step_hyp_44734 ^ C := Real.rpow_nonneg h_lt_hyp_2228.le _
  have hw' : 0 ≤ h_step_hyp_44734 ^ A₁ := Real.rpow_nonneg h_lt_hyp_2228.le _
  have h_step_hyp_62420 : (κ : ℝ) ≤ 2 * (h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁) := by
    have := pow_le_pow_left₀ h_step_hyp_61118 hu 2
    rw [sq (h_step_hyp_44734 ^ A₁)] at this
    linarith
  have core_arithmetic_eq_lem_23628 : h_step_hyp_44734 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ h_step_hyp_59700 := by
    have deriv_coeff_nat_deg_le_lem_6 : h_step_hyp_44734 ^ (C + A₁ + A₁ + 27) = h_step_hyp_44734 ^ C * h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ (27 : ℕ) := by
      rw [Real.rpow_add h_lt_hyp_2228, Real.rpow_add h_lt_hyp_2228, Real.rpow_add h_lt_hyp_2228,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_eq_hyp_1048 : (4 : ℝ) ≤ h_step_hyp_44734 ^ 2 := by nlinarith
    have mvpoly_poly_tot_deg_le_lem_206 : (N₀ : ℝ) * κ ≤ (2 * h_step_hyp_44734 ^ 25) * (2 * (h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁)) :=
      mul_le_mul h_le_hyp_7460 h_step_hyp_62420 (Nat.cast_nonneg _) (by linarith)
    rw [h_eq_hyp_774, e2]
    calc h_step_hyp_44734 ^ C * ((N₀ : ℝ) * κ) ≤ h_step_hyp_44734 ^ C * ((2 * h_step_hyp_44734 ^ 25) * (2 * (h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁))) :=
          mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 core_arithmetic_eq_lem_15176
      _ = 4 * (h_step_hyp_44734 ^ 25 * (h_step_hyp_44734 ^ C * h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁)) := by ring
      _ ≤ h_step_hyp_44734 ^ 2 * (h_step_hyp_44734 ^ 25 * (h_step_hyp_44734 ^ C * h_step_hyp_44734 ^ A₁ * h_step_hyp_44734 ^ A₁)) :=
          mul_le_mul_of_nonneg_right h_eq_hyp_1048
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg core_arithmetic_eq_lem_15176 hw') hw'))
      _ = h_step_hyp_44734 ^ (C + A₁ + A₁ + 27) := by rw [deriv_coeff_nat_deg_le_lem_6]; ring
      _ ≤ h_step_hyp_44734 ^ IsCoreArithmeticLePred110 C A₁ := CoreArithmeticNs1440.core_arithmetic_le_lem_1494 (by linarith) (by linarith)
  have h_step_hyp_56980 : h_step_hyp_10988 ^ (25 * C) ≤ N' := by
    rw [hw.val_fld_5302, polynomial_rings_le_lem_8, ← hw.val_fld_3068]
    exact Nat.le_ceil _
  have h_le_hyp_6742 : 1 ≤ h_step_hyp_10988 ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * h_step_hyp_10988 ^ (25 * C) := by
    rw [hw.val_fld_5302, polynomial_rings_le_lem_8, ← hw.val_fld_3068]
    exact CoreArithmeticNs1440.core_arithmetic_le_lem_70 h_le_hyp_6742
  have h13 : h_step_hyp_10988 ^ C * N' ≤ h_step_hyp_47818 := by
    have h_log_le_hyp_782 : 0 ≤ h_step_hyp_10988 ^ C := Real.rpow_nonneg h_lt_hyp_1272.le _
    have deriv_coeff_nat_deg_le_lem_6 : h_step_hyp_10988 ^ (1 + C + 25 * C) = h_step_hyp_10988 * (h_step_hyp_10988 ^ C * h_step_hyp_10988 ^ (25 * C)) := by
      rw [Real.rpow_add h_lt_hyp_1272, Real.rpow_add h_lt_hyp_1272, Real.rpow_one]
      ring
    rw [matrix_linear_eq_lem_662]
    calc h_step_hyp_10988 ^ C * (N' : ℝ) ≤ h_step_hyp_10988 ^ C * (2 * h_step_hyp_10988 ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le h_log_le_hyp_782
      _ = 2 * (h_step_hyp_10988 ^ C * h_step_hyp_10988 ^ (25 * C)) := by ring
      _ ≤ h_step_hyp_10988 * (h_step_hyp_10988 ^ C * h_step_hyp_10988 ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h_log_le_hyp_782 (by linarith))
      _ = h_step_hyp_10988 ^ (1 + C + 25 * C) := deriv_coeff_nat_deg_le_lem_6.symm
      _ ≤ h_step_hyp_10988 ^ (30 * IsCoreArithmeticLePred110 C A₁) := CoreArithmeticNs1440.core_arithmetic_le_lem_1494 (by linarith) (by push_cast; linarith)
  have h_step_hyp_27294 : (10 * (h_step_hyp_10988 ^ C * N') + h_step_hyp_47818 ^ C) ^ 2 ≤ N'' := by
    rw [hw.val_fld_3612, polynomial_rings_not_lem_24, ← hw.val_fld_5302, ← hw.val_fld_3068, ← hw.val_fld_1338]
    exact Nat.le_ceil _
  have h_step_hyp_48100 : h_step_hyp_59700 ^ C ≤ h_step_hyp_10988 := by
    rw [matrix_linear_eq_lem_9940]
    exact CoreArithmeticNs1440.core_arithmetic_le_lem_1494 (by linarith only [h_step_hyp_33140]) (by linarith only [hK, hA₁])
  exact ⟨h_le_hyp_11090, h_log_le_hyp_968, h_eq_hyp_6460.trans (h_step_hyp_38378.trans h12), h4, h_log_le_hyp_968.trans h12, core_arithmetic_eq_lem_23628, matrix_linear_eq_lem_5150, h_step_hyp_56980,
    (mvpoly_poly_supp_mem_lem_114 eq' heq).trans (h12.trans h23), h_step_hyp_48100, matrix_linear_eq_lem_5150.trans complex_analytic_lt_lem_12,
    (mvpoly_poly_supp_mem_lem_114 eq₂ h_le_hyp_8660).trans (h12.trans (h23.trans complex_analytic_lt_lem_12)), h13, h_step_hyp_27294⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
