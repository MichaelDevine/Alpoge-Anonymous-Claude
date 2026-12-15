module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

namespace CoreArithmeticNs332

theorem matrix_linear_prop_of_matrix_lem (h T M x N' N'' P Q m e e2 MatrixLinearNs1718 WittSubspaceNs1126 sumDef_210 sqrtNormIntegralDef : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (h_eq_hyp_322 : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (h_mem_hyp_1064 : sumDef_210 ≤ h) (hN' : N' ≤ M) (h_step_hyp_43518 : 0 ≤ N')
    (h_ne_zero_hyp_1820 : N'' ≤ M) (h_le_hyp_5214 : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (h_ne_zero_hyp_604 : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (matrix_linear_eq_lem_6442 : e2 ≤ x) (h_le_hyp_14096 : 0 ≤ e2)
    (hl : 0 ≤ sqrtNormIntegralDef) (val_fld_1682 : sqrtNormIntegralDef ≤ 1) (h_le_hyp_11368 : MatrixLinearNs1718 ≤ 5 * x ^ 5) (h_mem_hyp_2592 : WittSubspaceNs1126 ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * sqrtNormIntegralDef) + h * P * MatrixLinearNs1718 + sumDef_210) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * sqrtNormIntegralDef) + h * Q * WittSubspaceNs1126 ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * sqrtNormIntegralDef) + h * Q * WittSubspaceNs1126 + sumDef_210)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have h_le_hyp_8052 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have h_le_hyp_3834 : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have h_le_hyp_13410 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := h_le_hyp_13410.trans h_eq_hyp_322
  have h_le_hyp_14718 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have h_le_hyp_7484 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have h_le_hyp_3720 : 0 ≤ h * M := mul_nonneg hh M0
  have h_le_hyp_4506 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one h_le_hyp_3834)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := h_eq_hyp_322
  have h_prod_ne_zero_hyp_6 : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one h_le_hyp_3834)
  have h_ne_zero_hyp_754 : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_le_hyp_4506 hh
  have h_step_hyp_14360 : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have h_step_hyp_26376 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * sqrtNormIntegralDef ≤ x := (mul_le_of_le_one_right he0 val_fld_1682).trans he
  have matrix_linear_eq_lem_13418 : 0 ≤ e * sqrtNormIntegralDef := mul_nonneg he0 hl
  have h_le_hyp_8162 : e2 * sqrtNormIntegralDef ≤ x := (mul_le_of_le_one_right h_le_hyp_14096 val_fld_1682).trans matrix_linear_eq_lem_6442
  have h_le_hyp_11144 : 0 ≤ e2 * sqrtNormIntegralDef := mul_nonneg h_le_hyp_14096 hl
  have h_eq_hyp_5844 : m * (e * sqrtNormIntegralDef) ≤ x * x := mul_le_mul hm el matrix_linear_eq_lem_13418 x0
  have h_step_hyp_25784 : m * (e2 * sqrtNormIntegralDef) ≤ x * x := mul_le_mul hm h_le_hyp_8162 h_le_hyp_11144 x0
  have core_arithmetic_le_lem_4728 : h * P * m * (e * sqrtNormIntegralDef) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * sqrtNormIntegralDef) = (h * P) * (m * (e * sqrtNormIntegralDef)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) h_eq_hyp_5844 (mul_nonneg hm0 matrix_linear_eq_lem_13418) h_le_hyp_3720
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_le_hyp_14718 h_le_hyp_3720
      _ = h * (M * x ^ 6) := by ring
  have core_arithmetic_le_lem_2850 : h * P * MatrixLinearNs1718 ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * MatrixLinearNs1718 ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left h_le_hyp_11368 (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) h_le_hyp_3720
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have core_arithmetic_le_lem_3670 : sumDef_210 ≤ h * (M * x ^ 6) := h_mem_hyp_1064.trans (le_mul_of_one_le_right hh h_le_hyp_8052)
  have hI : h * P * m * (e * sqrtNormIntegralDef) + h * P * MatrixLinearNs1718 + sumDef_210 ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one h_le_hyp_8052); linarith
  have mvpolyPolyDef_950 : h * Q * m * (e2 * sqrtNormIntegralDef) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * sqrtNormIntegralDef) = (h * Q) * (m * (e2 * sqrtNormIntegralDef)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) h_step_hyp_25784 (mul_nonneg  hm0 h_le_hyp_11144) h_le_hyp_3720
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_le_hyp_14718 h_le_hyp_3720
      _ = h * (M * x ^ 6) := by ring
  have core_arithmetic_eq_lem_9840 : h * Q * WittSubspaceNs1126 ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * WittSubspaceNs1126 ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left h_mem_hyp_2592 (mul_nonneg hh h_ne_zero_hyp_604)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * sqrtNormIntegralDef) + h * P * MatrixLinearNs1718 + sumDef_210) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI h_step_hyp_43518
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have matrix_eq_zero_lem_168 : 10 * (h * Q * m * (e2 * sqrtNormIntegralDef) + h * Q * WittSubspaceNs1126 + sumDef_210) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * sqrtNormIntegralDef) + h * Q * WittSubspaceNs1126 + sumDef_210)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_le_hyp_5214
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1820 (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end CoreArithmeticNs332

theorem core_arithmetic_le_lem_3706 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * AlgClosureLoc4 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  refine ⟨max c ⌈2 * absAbsDef_14 C A₁ a + 7⌉₊, ?_⟩
  intro mvpolyPolyDef_574 h_step_hyp_22396 B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, h_le_hyp_7448, -, -, -, h_le_hyp_7014, h_step_hyp_45986, h_step_hyp_41840, h_step_hyp_29770, h_step_hyp_51752, h_step_hyp_57970, h_step_hyp_24890, -, -, h_le_hyp_10594, h_eq_hyp_6460, h_step_hyp_23842⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
  have h_le_hyp_6614 : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) h_le_hyp_6614
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have val_fld_5594 : (0 : ℝ) ≤ C := le_trans zero_le_one h0.prop_fld_1250
  have hp0 : 0 ≤ absAbsDef_14 C A₁ a := by
    unfold absAbsDef_14 polynomial_rings_le_lem_12
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (IsCoreArithmeticLePred110 C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) val_fld_5594) h1) h3
    linarith [h0.prop_fld_120]
  have hM1 : 1 ≤ x ^ absAbsDef_14 C A₁ a := Real.one_le_rpow x1 hp0
  have val_fld_5822 : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.artin_galois_le_lem_1846
  have h_mem_hyp_1064 : T ^ c ≤ h := (pow_le_pow_right₀ val_fld_5822 (le_of_max_le_left h_step_hyp_22396)).trans hW.prop_fld_1688
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one val_fld_5822) c) h_mem_hyp_1064
  have h_eq_hyp_322 : (x ^ absAbsDef_14 C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * absAbsDef_14 C A₁ a + 7) = (x ^ absAbsDef_14 C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * absAbsDef_14 C A₁ a + 7 = absAbsDef_14 C A₁ a + absAbsDef_14 C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * absAbsDef_14 C A₁ a + 7) ≤ x ^ ((⌈2 * absAbsDef_14 C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have matrix_linear_eq_lem_662 : x ^ ⌈2 * absAbsDef_14 C A₁ a + 7⌉₊ ≤ x ^ mvpolyPolyDef_574 := pow_le_pow_right₀ x1 (le_of_max_le_right h_step_hyp_22396)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (matrix_linear_eq_lem_662.trans hW.artin_galois_le_lem_1846)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.prop_fld_2204
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have h_step_hyp_62116 : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.combinatorics_graph_le_lem_680
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have h_le_hyp_8660 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.val_fld_5354]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have val_fld_1682 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.prop_fld_312
  have prop_fld_734 : ε ≤ 1 := hW.card_le_lem_534.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have core_arithmetic_le_lem_3286 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have h_mem_hyp_258 : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_le_hyp_10594 val_fld_5594
        _ = 4 * C / cp := by ring
        _ ≤ x := h_step_hyp_23842
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul prop_fld_734 hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have polynomial_rings_eq_lem_5442 : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) val_fld_1682).trans h_step_hyp_57970
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608) polynomial_rings_eq_lem_5442 2
    have matrix_linear_le_lem_2088 : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have matrix_linear_lt_lem_352 : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.submodule_le_lem_128.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have h_le_hyp_3156 : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have polynomial_rings_eq_lem_496 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.prop_fld_590; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul h_mem_hyp_258 hb polynomial_rings_eq_lem_496 x0.le
      _ = 4 * x ^ 4 := by ring
  have h_le_hyp_13642 : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → AlgClosureLoc4 C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ IsConvexMeasureExistsPred82
    unfold AlgClosureLoc4
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) val_fld_5594
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right h_eq_hyp_6460 (add_nonneg IsConvexMeasureExistsPred82 (sq_nonneg x))
  have h_le_hyp_11368 : AlgClosureLoc4 C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := h_le_hyp_13642 _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have h_mem_hyp_2592 : AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := h_le_hyp_13642 _ _ h_le_hyp_11368 (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ absAbsDef_14 C A₁ a := by
    have := h_step_hyp_51752.trans h_le_hyp_7448; push_cast at this; exact this
  have h_le_hyp_10492 : (1 : ℝ) ≤ N' := by exact_mod_cast h_le_hyp_7014
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ absAbsDef_14 C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 h_le_hyp_10492
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ absAbsDef_14 C A₁ a := hPN
  exact CoreArithmeticNs332.matrix_linear_prop_of_matrix_lem h T (x ^ absAbsDef_14 C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) h_le_hyp_6614 hM1 h_eq_hyp_322 hh
    h_mem_hyp_1064 (h_step_hyp_41840.trans h_le_hyp_7448) (Nat.cast_nonneg _) h_step_hyp_29770 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) h_step_hyp_62116
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) h_le_hyp_8660 (Nat.cast_nonneg _) h_ne_zero_hyp_608 val_fld_1682 h_le_hyp_11368 h_mem_hyp_2592

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

