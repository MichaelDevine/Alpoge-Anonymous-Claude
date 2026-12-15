module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

private theorem core_arithmetic_le_lem_4058 {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have h_step_hyp_47216 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK polynomial_rings_eq_lem_496
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have h_step_hyp_51122 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have h_eq_hyp_4282 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have h_le_hyp_10626 : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have core_arithmetic_eq_lem_18972 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have h_eq_hyp_1246 := mul_le_mul_of_nonneg_right (h_step_hyp_47216 19 (by norm_num)) (hpos 120)
  have h_eq_hyp_7002 := mul_le_mul_of_nonneg_right (h_step_hyp_47216 18 (by norm_num)) (hpos 120)
  have h_eq_hyp_1720 := mul_le_mul_of_nonneg_right (h_step_hyp_47216 17 (by norm_num)) (hpos 120)
  have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_right (h_step_hyp_47216 6 (by norm_num)) (hpos 130)
  have h_eq_hyp_6894 := hpos 120
  have h_eq_hyp_4976 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_step_hyp_51122] at hK; linarith
  · rw [h_eq_hyp_4282] at hU; linarith
  · rw [h_le_hyp_10626] at hS; linarith
  · rw [core_arithmetic_eq_lem_18972] at hF; linarith

theorem core_arithmetic_le_lem_1356 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_hyp_20850 : ℕ, ∀ mvpolyPolyDef_574 : ℕ, h_step_hyp_20850 ≤ mvpolyPolyDef_574 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct8 mvpolyPolyDef_574 B x a n T h Y E ρ o ε U δ →
      (sqrtDef_8 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (coreArithmeticDef_426 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (sqrtDef_18 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (sqrtDef_18 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * absAbsDef_14 C A₁ a⌉₊ + 600, ?_⟩
  intro mvpolyPolyDef_574 h_step_hyp_22396 B
  obtain ⟨x₁, hx₁⟩ := core_arithmetic_le_lem_3976 C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, complex_analytic_lt_lem_12, h_mem_hyp_4380, h_step_hyp_53378, -, -, -, -, hN', h_ne_zero_hyp_1820, -, -, hnx, h_le_hyp_7764, -, -, h_eq_hyp_6460, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 hw
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have h_le_hyp_10710 : (600 : ℝ) ≤ mvpolyPolyDef_574 := by exact_mod_cast (show 600 ≤ mvpolyPolyDef_574 by omega)
  have h_eq_hyp_2550 : 100 * absAbsDef_14 C A₁ a ≤ mvpolyPolyDef_574 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * absAbsDef_14 C A₁ a⌉₊ ≤ mvpolyPolyDef_574 by omega))
  have hT := hW.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have val_fld_2864 : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have h_lt_hyp_602 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ absAbsDef_14 C A₁ a ≤ s ^ 2 := by
    have h1 := core_arithmetic_le_lem_656 (s := 1 / 100) hT hx1 (by norm_num) (show absAbsDef_14 C A₁ a ≤ mvpolyPolyDef_574 * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := core_arithmetic_le_lem_656 (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := core_arithmetic_le_lem_656 (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ h_lt_hyp_602.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 h_lt_hyp_602.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v core_arithmetic_eq_lem_15176 =>
    (Real.sqrt_le_sqrt core_arithmetic_eq_lem_15176).trans_eq (Real.sqrt_sq h_lt_hyp_602.le)
  have h_le_hyp_13060 : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at h_step_hyp_53378; linarith
  have h_le_hyp_12070 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have h_le_hyp_7366 : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_le_hyp_7764
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have val_fld_5610 := h0.prop_fld_1250
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul h_eq_hyp_6460 (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have IsNormLePred22 : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul val_fld_2864,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg val_fld_2864]
  have core_arithmetic_eq_lem_18972 := IsNormLePred22 120 (6 / 10) (by norm_num)
  have h_eq_hyp_5750 := IsNormLePred22 140 (7 / 10) (by norm_num)
  have core_arithmetic_eq_lem_2660 := IsNormLePred22 180 (9 / 10) (by norm_num)
  have h_step_hyp_31906 := IsNormLePred22 130 (13 / 20) (by norm_num)
  have ho := hW.core_arithmetic_le_lem_2186
  rw [h_eq_hyp_5750] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [sqrtDef_18, coreArithmeticDef_426, sqrtDef_8]
  rw [core_arithmetic_eq_lem_18972, core_arithmetic_eq_lem_2660, h_step_hyp_31906]
  exact core_arithmetic_le_lem_4058 (inv_pos.2 h_lt_hyp_602) hy (Real.sqrt_nonneg _) (key _ (hsq _ h_le_hyp_13060))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ h_le_hyp_12070))
    (Real.sqrt_nonneg _) (key _ (hsq _ h_le_hyp_7366)) ho

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
