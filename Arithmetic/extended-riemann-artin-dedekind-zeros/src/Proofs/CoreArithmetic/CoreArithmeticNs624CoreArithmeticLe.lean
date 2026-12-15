module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs624

open ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

theorem core_arithmetic_le_lem_1858 {x T s k : ℝ} {mvpolyPolyDef_574 : ℕ} (hT : x ^ mvpolyPolyDef_574 ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ mvpolyPolyDef_574 * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (pow_pos hx0 mvpolyPolyDef_574) hT
  rw [Real.rpow_neg val_fld_2864.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (core_arithmetic_le_lem_656 hT hx hs hk)

theorem core_arithmetic_le_lem_5760 {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem core_arithmetic_exists_lem_516 {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs624

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

open ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs624

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_lem_2722 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε ≤ 1 / 4) ∧
      (combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (coreArithmeticDef_1410 C A r N₀ κ h_step_hyp_59700 T o ε ≤ 1) ∧
      (10 * coreArithmeticDef_1410 C A r N₀ κ h_step_hyp_59700 T o ε + coreArithmeticDef_1774 T ≤ MatrixLinearNs730 * ε + x ^ (-(A₁ / 3))) ∧
      (10 * IsZmodEqPred32 C A r N₀ κ h_step_hyp_59700 T o δ + coreArithmeticDef_1774 T ≤ MatrixLinearNs730 * δ + x ^ (-(A₁ / 3))) ∧
      (C * sqrtDef_6 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + coreArithmeticDef_1774 T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|absAbsDef_14 C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro mvpolyPolyDef_574 h_step_hyp_22396 B
  by_cases val_fld_2606 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.val_fld_5984 val_fld_2606⟩
  obtain ⟨h_step_hyp_49596, h_step_hyp_11062⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  obtain ⟨h_step_hyp_51012, h_step_hyp_51220⟩ := log_le_lem_1054 (8 * C ^ 2) ϑ val_fld_2606
  refine ⟨max (max h_step_hyp_49596 h_step_hyp_51012) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 w
    T hh Y E ρ o ε U δ hw
  have hxa : h_step_hyp_49596 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : h_step_hyp_51012 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h_step_hyp_38378, h_step_hyp_1242, h_step_hyp_3180, h_step_hyp_43574, h_step_hyp_19586, h_step_hyp_56034, -, -, -, -, h_step_hyp_60188, -, -, -, hnx, h_le_hyp_7764, -, -, -, -⟩ :=
    h_step_hyp_11062 x hxa η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 w
  obtain ⟨h_eq_hyp_1320, h_log_hyp_524, -⟩ := h_step_hyp_51220 x hxb
  have hC : 1 ≤ C := h0.prop_fld_1250
  have val_fld_5594 : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.prop_fld_120
  have hx1 : 1 ≤ x := h0.prop_fld_146
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg val_fld_5594] at hxc
  have h_eq_hyp_92 : C ≤ C ^ 2 := by nlinarith [mul_nonneg val_fld_5594 (sub_nonneg.2 hC)]
  have h_le_hyp_15458 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have h_le_hyp_188 : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg val_fld_5594 3) (sub_nonneg.2 hC)]
  have h_le_hyp_868 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have h_step_hyp_40238 : 0 ≤ C ^ 2 := sq_nonneg C
  have h_step_hyp_59368 : 0 ≤ C ^ 3 := pow_nonneg val_fld_5594 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have polynomial_rings_lt_lem_106 : 0 ≤ polynomial_rings_le_lem_12 a := by unfold polynomial_rings_le_lem_12; have := le_max_right a 4; linarith
  have h_supp_mem_hyp_66 : 0 ≤ absAbsDef_14 C A₁ a := by
    unfold absAbsDef_14
    have : 0 ≤ 200 * C * polynomial_rings_le_lem_12 a * (IsCoreArithmeticLePred110 C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) val_fld_5594) polynomial_rings_lt_lem_106) (by positivity)
    linarith
  have h_abs_le_hyp_222 : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|absAbsDef_14 C A₁ a| + |A₁| + 6) ≤ mvpolyPolyDef_574 :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h_step_hyp_22396)
  rw [abs_of_nonneg h_supp_mem_hyp_66, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at h_abs_le_hyp_222
  have hT : x ^ mvpolyPolyDef_574 ≤ T := hw.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (pow_pos hx0 mvpolyPolyDef_574) hT
  have hε0 : 0 ≤ ε := hw.prop_fld_312
  have prop_fld_1244 : 0 ≤ δ := hw.prop_fld_1998
  have h_le_hyp_1724 : 0 ≤ o := hw.prop_fld_1642
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_ne_zero_hyp_604 : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_step_hyp_9322 : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      core_arithmetic_exists_lem_516 hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_hyp_11334 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      core_arithmetic_exists_lem_516 hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_le_hyp_7894 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_7894 polynomial_rings_eq_lem_1442]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC polynomial_rings_eq_lem_1442]
  have val_fld_2826 : coreArithmeticDef_1774 T ≤ q := by
    rw [hq]; unfold coreArithmeticDef_1774
    exact core_arithmetic_le_lem_1858 hT hx1 (by norm_num) (by norm_num; linarith)
  have h_le_hyp_1326 : 0 ≤ coreArithmeticDef_1774 T := by unfold coreArithmeticDef_1774; exact (Real.rpow_pos_of_pos val_fld_2864 _).le
  have ho : o ≤ x ^ (-(absAbsDef_14 C A₁ a + A₁ + 6)) :=
    le_trans hw.core_arithmetic_le_lem_2186 (core_arithmetic_le_lem_1858 hT hx1 (by norm_num) (by linarith))
  have h_le_hyp_1528 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    core_arithmetic_le_lem_1858 hT hx1 (by norm_num) (by linarith)
  have h_step_hyp_53286 : T⁻¹ ≤ x ^ (-(absAbsDef_14 C A₁ a + A₁ + 4)) := by
    have := core_arithmetic_le_lem_1858 (s := 1) (k := absAbsDef_14 C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have h_le_hyp_11896 : h_step_hyp_59700 ≤ x ^ absAbsDef_14 C A₁ a := h_step_hyp_3180.trans (h_step_hyp_43574.trans h_step_hyp_19586)
  have hP1 : 1 ≤ x ^ absAbsDef_14 C A₁ a := Real.one_le_rpow hx1 h_supp_mem_hyp_66
  have h_le_hyp_2272 : (N₀ : ℝ) * κ ≤ x ^ absAbsDef_14 C A₁ a := by push_cast at h_step_hyp_56034; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ absAbsDef_14 C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ absAbsDef_14 C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ absAbsDef_14 C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ absAbsDef_14 C A₁ a := h_step_hyp_60188.trans h_step_hyp_19586
  have h_le_hyp_4772 : 0 ≤ sqrtDef_8 N₀ κ T o := by
    unfold sqrtDef_8
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_le_hyp_1724) (Real.rpow_pos_of_pos val_fld_2864 _).le
  have h_le_hyp_2376 : sqrtDef_8 N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold sqrtDef_8
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ absAbsDef_14 C A₁ a * x ^ (-(absAbsDef_14 C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho h_le_hyp_1724 (by linarith)
    rw [core_arithmetic_exists_lem_516 hx0 (show absAbsDef_14 C A₁ a + -(absAbsDef_14 C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_hyp_8094 : (2 : ℝ) * r ≤ n := by exact_mod_cast h_le_hyp_7764
  have hr : (r : ℝ) ≤ x := by linarith
  have norm_le_lem_480 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      core_arithmetic_exists_lem_516 hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have h_mem_hyp_552 : 0 ≤ (r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o := mul_nonneg (sq_nonneg _) h_le_hyp_4772
  have hO : (r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul norm_le_lem_480 h_le_hyp_2376 h_le_hyp_4772 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.sum_eq_lem_1748
  have h_le_hyp_1152 : x ≤ h_step_hyp_59700 := h_step_hyp_38378.trans h_step_hyp_1242
  have h_ne_zero_hyp_1506 : 0 ≤ h_step_hyp_59700 ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : h_step_hyp_59700 ^ (-A) ≤ q := by rw [hA, hq]; exact core_arithmetic_le_lem_5760 hx0 h_le_hyp_1152 (by linarith)
  have h_step_hyp_6192 : T⁻¹ ≤ q :=
    h_step_hyp_53286.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have h_step_hyp_44056 : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' h_step_hyp_53286 (inv_nonneg.2 val_fld_2864.le) (by linarith)
    rw [core_arithmetic_exists_lem_516 hx0 (show absAbsDef_14 C A₁ a + -(absAbsDef_14 C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have h_card_le_hyp_258 : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := h_eq_hyp_1320.trans h0.prop_fld_2204
  have h_log_le_hyp_998 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_le_hyp_102 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have h_log_le_hyp_662 : 0 ≤ Real.log x ^ 6 := pow_nonneg h_log_le_hyp_998 6
  have h_le_hyp_11468 : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_102 (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have h_step_hyp_17672 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h_le_hyp_10118 := hw.card_le_lem_534
    rw [Real.rpow_neg core_arithmetic_le_lem_1142, Real.rpow_two] at h_le_hyp_10118
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_10118 (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h_lt_hyp_398 : 64 * (C ^ 4 * ε) ≤ 1 := by
    have h_le_hyp_118 : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_le_hyp_11468 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_118 hε0]
  have hCf : 10 * C ^ 3 ≤ MatrixLinearNs730 := by
    rw [w.val_fld_850]; unfold coeff_eq_lem_6
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.val_fld_2978).le
    have h2 : (0 : ℝ) ≤ (combinatoricsGraphDef_634 C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε
      = C ^ 2 * ε + C * coreArithmeticDef_1774 T + C * ((r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o) + h_step_hyp_59700 ^ (-A) := by
    unfold combinatoricsGraphDef_120; ring
  have artin_galois_eq_lem_10008 : coreArithmeticDef_1410 C A r N₀ κ h_step_hyp_59700 T o ε = C ^ 3 * ε + C ^ 2 * coreArithmeticDef_1774 T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o) + C * h_step_hyp_59700 ^ (-A) + C * coreArithmeticDef_1774 T := by
    unfold coreArithmeticDef_1410 combinatoricsGraphDef_120; ring
  have h_step_hyp_20084 : IsZmodEqPred32 C A r N₀ κ h_step_hyp_59700 T o δ = C ^ 3 * δ + C ^ 2 * coreArithmeticDef_1774 T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o) + C * h_step_hyp_59700 ^ (-A) + C * coreArithmeticDef_1774 T := by
    unfold IsZmodEqPred32; ring
  have p1 := mul_le_mul_of_nonneg_left val_fld_2826 val_fld_5594
  have p2 := mul_le_mul_of_nonneg_left hO val_fld_5594
  have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left val_fld_2826 h_step_hyp_40238
  have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left hO h_step_hyp_40238
  have core_arithmetic_iff_lem_736 := mul_le_mul_of_nonneg_left hG val_fld_5594
  have matrix_linear_eq_lem_10522 := mul_le_mul_of_nonneg_right h_eq_hyp_92 polynomial_rings_eq_lem_1442
  have val_fld_5902 := mul_le_mul_of_nonneg_right h_le_hyp_15458 polynomial_rings_eq_lem_1442
  have core_arithmetic_le_lem_5828 := mul_le_mul_of_nonneg_right hC polynomial_rings_eq_lem_1442
  have h_eq_hyp_2622 := mul_le_mul_of_nonneg_right h_le_hyp_188 hε0
  have h_eq_hyp_1038 := mul_le_mul_of_nonneg_right (h_le_hyp_15458.trans h_le_hyp_188) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have matrix_linear_iff_lem_1236 := mul_le_mul_of_nonneg_right hCf prop_fld_1244
  have h_step_hyp_13354 := mul_le_mul_of_nonneg_right h_le_hyp_188 prop_fld_1244
  have he0 : 0 ≤ combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε := by
    rw [heU]
    have := mul_nonneg h_step_hyp_40238 hε0; have := mul_nonneg val_fld_5594 h_le_hyp_1326; have := mul_nonneg val_fld_5594 h_mem_hyp_552
    linarith
  have heB : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have h_step_hyp_15620 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_log_le_hyp_522 : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ h_log_le_hyp_998 h_step_hyp_15620 6
  have h_le_hyp_2372 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.tensor_liouville_le_lem_26
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') polynomial_rings_mem_of_mvpoly_poly_lem_170.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have prop_fld_1452 : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul h_le_hyp_2372 h_log_le_hyp_522 h_log_le_hyp_662 hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have h_step_hyp_47216 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left prop_fld_1452 polynomial_rings_eq_lem_1442)
      (mul_nonneg polynomial_rings_eq_lem_1442 (mul_nonneg core_arithmetic_le_lem_1142 h_log_le_hyp_662)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have h_step_hyp_49696 : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have linear_recurrence_eq_lem_486 : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 core_arithmetic_le_lem_1142)
    have linear_recurrence_eq_lem_500 : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB core_arithmetic_le_lem_1142)
      positivity
    have linear_recurrence_eq_lem_320 : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right h_step_hyp_17672 (by positivity)
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right h_card_le_hyp_258 core_arithmetic_le_lem_1142
    have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_right h_step_hyp_47216 (sq_nonneg (n : ℝ))
    have core_arithmetic_le_of_matrix_zmod_lem : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have core_arithmetic_eq_lem_3242 : C * sqrtDef_6 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + coreArithmeticDef_1774 T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * sqrtDef_8 N₀ κ T o)
        + 2 * (C ^ 2 * coreArithmeticDef_1774 T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + coreArithmeticDef_1774 T := by
    unfold sqrtDef_6; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.inj_le_lem_42; linarith
  have h_le_hyp_5428 : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have h_le_hyp_896 : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_step_hyp_36490 : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have core_arithmetic_eq_lem_15176 : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_5428 hs0) h_step_hyp_59368
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left h_le_hyp_896 h_step_hyp_59368
  have abelian_heights_eq_lem_2914 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 h_ne_zero_hyp_604
  have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left hO h_step_hyp_59368
  have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_left h_step_hyp_6192 h_step_hyp_59368
  have core_arithmetic_exists_lem_1208 := mul_le_mul_of_nonneg_left h_step_hyp_44056 h_step_hyp_59368
  refine ⟨?_, h_step_hyp_49696, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [artin_galois_eq_lem_10008]; linarith
  · rw [artin_galois_eq_lem_10008]; linarith
  · rw [h_step_hyp_20084]; linarith
  · rw [core_arithmetic_eq_lem_3242, hs]; linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
