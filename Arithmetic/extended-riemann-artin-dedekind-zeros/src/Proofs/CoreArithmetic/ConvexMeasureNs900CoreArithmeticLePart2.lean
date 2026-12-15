module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

theorem core_arithmetic_le_lem_6350 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1) ≤ MatrixLinearNs730 * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun mvpolyPolyDef_574 h_step_hyp_22396 B => ?_⟩
  by_cases val_fld_2606 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.val_fld_5984 val_fld_2606
  obtain ⟨polynomial_rings_eq_lem_7034, hxF⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  obtain ⟨abelianHeightsDef_238, hxL⟩ := log_le_lem_1054 4 ϑ val_fld_2606
  refine ⟨|polynomial_rings_eq_lem_7034| + |abelianHeightsDef_238| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 W T h Y E ρ o ε U δ IsExpNormAbsNePred
  have h_le_hyp_2488 : polynomial_rings_eq_lem_7034 ≤ x := by linarith [le_abs_self polynomial_rings_eq_lem_7034, abs_nonneg abelianHeightsDef_238, abs_nonneg polynomial_rings_eq_lem_7034]
  have h_le_hyp_14398 : abelianHeightsDef_238 ≤ x := by linarith [le_abs_self abelianHeightsDef_238, abs_nonneg abelianHeightsDef_238, abs_nonneg polynomial_rings_eq_lem_7034]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg abelianHeightsDef_238, abs_nonneg polynomial_rings_eq_lem_7034]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_57970, hn1, h_le_hyp_7764, -, h_le_hyp_10594, h_eq_hyp_6460, -⟩ :=
    hxF x h_le_hyp_2488 η n m L side H0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 W
  obtain ⟨h_eq_hyp_1320, -, -⟩ := hxL x h_le_hyp_14398
  have hx1 : 1 ≤ x := H0.prop_fld_146
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have val_fld_5610 : 1 ≤ C := H0.prop_fld_1250
  have hcp : 0 < cp := H0.val_fld_2978
  have val_fld_5822 : 1 ≤ T := (one_le_pow₀ hx1).trans IsExpNormAbsNePred.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_22396 : (3000 : ℝ) ≤ mvpolyPolyDef_574 := by exact_mod_cast h_step_hyp_22396
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := core_arithmetic_le_lem_656 (k := 1) (s := 1 / 2000) IsExpNormAbsNePred.artin_galois_le_lem_1846 hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with h_step_hyp_27284
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_log_height_hyp_12 : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [h_step_hyp_27284, Real.log_rpow val_fld_2864]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log T := Real.log_nonneg val_fld_5822
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul h_eq_hyp_6460 hnx core_arithmetic_le_lem_1142 hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul h_eq_hyp_6460 (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := core_arithmetic_le_lem_656 (k := 3) (s := 1 / 1000) IsExpNormAbsNePred.artin_galois_le_lem_1846 hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have h_le_hyp_4690 : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have h_finrank_le_hyp : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left h_log_height_hyp_12; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := IsExpNormAbsNePred.combinatorics_graph_le_lem_2790
  have h_le_hyp_2696 : 0 ≤ C * n := by positivity
  have h_mem_hyp_258 : 0 ≤ C * r := by positivity
  have polynomial_rings_eq_lem_5442 : 0 ≤ side * Real.log 2 := by positivity
  have h_le_hyp_4608 : 0 ≤ eq' * Real.log 2 := by positivity
  have polynomial_rings_eq_lem_148 : 0 ≤ c * Real.log T := by positivity
  have matrix_linear_exists_lem_1318 : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by
    have h := H0.prop_fld_2204
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 val_fld_2606.le
    linarith
  have hε := IsExpNormAbsNePred.card_le_lem_534
  have h_step_hyp_17672 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg core_arithmetic_le_lem_1142, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have h_step_hyp_15620 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hs0
    linarith [H0.tensor_liouville_le_lem_26]
  have h_step_hyp_21172 : 0 ≤ side * Real.log 2 := polynomial_rings_eq_lem_5442
  have hε0 := IsExpNormAbsNePred.prop_fld_312
  have h_step_hyp_63368 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.prop_fld_2204]
  have h_step_hyp_13668 : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ h_step_hyp_21172 hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul h_step_hyp_17672 (mul_le_mul_of_nonneg_left h_step_hyp_63368 core_arithmetic_le_lem_1142) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set ConvexMeasureNs1494 : ℝ := E + n ^ 2 with h_prod_eq_hyp_8
  have h_step_hyp_4904 := IsExpNormAbsNePred.prop_fld_590
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ h_le_hyp_3954
  have val_fld_3716 : 1 ≤ ConvexMeasureNs1494 := by linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have core_arithmetic_prop_lem_2620 : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * ConvexMeasureNs1494 := by linarith
  have h_eq_zero_hyp_18 : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * ConvexMeasureNs1494 := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * ConvexMeasureNs1494) := mul_le_mul h_le_hyp_10594 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * ConvexMeasureNs1494)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * ConvexMeasureNs1494)) = P * ConvexMeasureNs1494 := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * ConvexMeasureNs1494 := h2.trans h3.le
  have h_le_hyp_14628 : (n : ℝ) ^ 2 ≤ ConvexMeasureNs1494 := by linarith
  have h_le_hyp_13642 : ∀ X K : ℝ, X ≤ K * ConvexMeasureNs1494 → AlgClosureLoc4 C n X ≤ C * (K + 1) * ConvexMeasureNs1494 := by
    intro X K hX
    unfold AlgClosureLoc4
    have : X + n ^ 2 ≤ (K + 1) * ConvexMeasureNs1494 := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * ConvexMeasureNs1494) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * ConvexMeasureNs1494 := by ring
  have hA1 := h_le_hyp_13642 _ _ hX1
  have hA2 := h_le_hyp_13642 _ _ hA1
  have hfin : C * (AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * ConvexMeasureNs1494 := by
    have : AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * ConvexMeasureNs1494 := by linarith
    calc C * (AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * ConvexMeasureNs1494) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * ConvexMeasureNs1494 := by ring
  have h_step_hyp_40776 : C * (C * (C * (P + 1) + 1) + 1) ≤ MatrixLinearNs730 := by
    rw [W.val_fld_850]
    unfold coeff_eq_lem_6
    have h_eq_hyp_1426 : (0 : ℝ) ≤ combinatoricsGraphDef_634 C := Nat.cast_nonneg _
    have val_fld_1626 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ val_fld_5610 (by norm_num)
    have val_fld_1540 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ val_fld_5610 (by norm_num)
    have val_fld_4990 : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ val_fld_5610 (show 1 ≤ 4 by norm_num)
      simpa using this
    have matrix_linear_eq_lem_5150 : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have h_le_hyp_13418 : 0 ≤ 1 / cp := by positivity
    have h_ne_zero_hyp_1670 : 0 ≤ C ^ 4 := by positivity
    have h_le_hyp_11522 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [matrix_linear_eq_lem_5150]
    linarith
  calc C * (AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * ConvexMeasureNs1494 := hfin
    _ ≤ MatrixLinearNs730 * ConvexMeasureNs1494 := mul_le_mul_of_nonneg_right h_step_hyp_40776 (by linarith)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
