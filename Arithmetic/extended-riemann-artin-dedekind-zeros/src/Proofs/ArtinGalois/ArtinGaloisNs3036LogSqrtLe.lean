module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_sqrt_le_lem_42 (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (h_step_hyp_57078 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y artinGaloisDef_1328 q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → artinGaloisDef_1328 ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ coreArithmeticDef_1700 a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ coreArithmeticDef_1700 a cH →
      coreArithmeticDef_2394 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ coreArithmeticDef_2394 d q₀ x a ∧
      x ≤ coreArithmeticDef_2394 d q₀ x a ∧ artinGaloisDef_1328 ^ 10 ≤ coreArithmeticDef_2394 d q₀ x a ∧ Real.log lo ≤ Real.sqrt (coreArithmeticDef_2394 d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (coreArithmeticDef_2394 d q₀ x a) ∧ 10 * |h_step_hyp_57078| * max artinGaloisDef_1328 1 ≤ coreArithmeticDef_2394 d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ coreArithmeticDef_2394 d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ coreArithmeticDef_2394 d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ coreArithmeticDef_2394 d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ coreArithmeticDef_2394 d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := coreArithmeticDef_1700 a cH with h_step_hyp_33144
  have h_le_hyp_15012 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [h_step_hyp_33144, coreArithmeticDef_1700]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg h_step_hyp_57078
  set T : ℝ := 4 * |B| + 50 * |h_step_hyp_57078| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y artinGaloisDef_1328 q q₀ hlo h_le_hyp_11400 hY prop_fld_2202 norm_le_lem_540 hq h_step_hyp_44498 h_step_hyp_8164 => ?_⟩
  have h_ne_zero_hyp_2010 : 10 ≤ T := by linarith
  have h_step_hyp_26376 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_hyp_20156 : T ≤ x := le_trans h_step_hyp_26376 hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_le_hyp_11280 : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_ne_zero_hyp_2010 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have matrix_linear_prop_lem_1010 : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_tendsto_hyp_58 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [matrix_linear_prop_lem_1010]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) matrix_linear_exists_lem_1318 h4
  have h_le_hyp_1836 : 10 ≤ t := le_trans h_ne_zero_hyp_2010 h_tendsto_hyp_58
  have h_log_hyp_534 : Real.log x ≤ 4 * t := by
    rw [← matrix_linear_prop_lem_1010, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have h_log_lt_hyp_58 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_le_hyp_290 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have h_sqrt_hyp_64 : Real.sqrt x = t ^ 2 := by
    rw [← matrix_linear_prop_lem_1010, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC h_step_hyp_44498
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₀ := by linarith
  have h_le_hyp_12590 : (2 : ℝ) ≤ q₀ := by linarith
  have h_norm_lt_hyp_98 : (0 : ℝ) < q₀ := by linarith
  have h_le_hyp_938 : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_hyp_20434 : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_hyp_10202 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ polynomial_rings_eq_lem_774
  have IsConvexMeasureExistsPred82 : coreArithmeticDef_2394 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have h_step_hyp_54742 : x ≤ coreArithmeticDef_2394 d q₀ x a :=
    le_trans h_step_hyp_20434 (by rw [IsConvexMeasureExistsPred82]; exact le_mul_of_one_le_left h_le_hyp_938 h_le_hyp_10202)
  have h_exp_le_hyp_120 : (q₀ : ℝ) ^ (10 * d) ≤ coreArithmeticDef_2394 d q₀ x a := by
    rw [IsConvexMeasureExistsPred82]; exact le_mul_of_one_le_right (by positivity) hxa
  have h_ne_zero_hyp_1822 : t ^ 2 ≤ Real.sqrt (coreArithmeticDef_2394 d q₀ x a) := by
    rw [← h_sqrt_hyp_64]; exact Real.sqrt_le_sqrt h_step_hyp_54742
  have hBt : 4 * |B| ≤ t := by linarith
  have h_log_le_hyp_456 : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_log_lt_hyp_58
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left h_log_hyp_534 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt matrix_linear_exists_lem_1318
    linarith
  have h_log_le_hyp_874 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) h_le_hyp_11400
  have h_le_hyp_15048 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : coreArithmeticDef_2394 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have h_le_hyp_5882 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ h_norm_lt_hyp_98.le h_step_hyp_8164 _
    have h_step_hyp_60530 : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have matrix_linear_eq_lem_5150 : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [h_step_hyp_33144, coreArithmeticDef_1700]
      push_cast
      linarith
    calc coreArithmeticDef_2394 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_le_hyp_5882 h_le_hyp_938
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right h_step_hyp_60530 h_le_hyp_938
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 matrix_linear_eq_lem_5150
  have h_le_hyp_6440 : 10 * |h_step_hyp_57078| * max artinGaloisDef_1328 1 ≤ coreArithmeticDef_2394 d q₀ x a := by
    have hm : max artinGaloisDef_1328 1 ≤ 1 + 4 * t := by
      rcases le_or_gt artinGaloisDef_1328 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : artinGaloisDef_1328 ≤ artinGaloisDef_1328 ^ 10 := by
          calc artinGaloisDef_1328 = artinGaloisDef_1328 ^ 1 := (pow_one _).symm
            _ ≤ artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |h_step_hyp_57078| ≤ t := by linarith
    have h1 : 10 * |h_step_hyp_57078| * max artinGaloisDef_1328 1 ≤ 10 * |h_step_hyp_57078| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |h_step_hyp_57078| * 1 ≤ |h_step_hyp_57078| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |h_step_hyp_57078| * t ≤ t * t := mul_le_mul_of_nonneg_right hct matrix_linear_exists_lem_1318
    have h4 : t * t ≤ x := by
      rw [← matrix_linear_prop_lem_1010]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [h_le_hyp_1836]
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (mul_nonneg matrix_linear_exists_lem_1318 matrix_linear_exists_lem_1318)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have h_lt_hyp_1172 : 0 < lo := by linarith
    have h_ne_zero_hyp_1368 : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos h_norm_lt_hyp_98 _
    have h_le_hyp_4022 : 0 < lo ^ 3 := pow_pos h_lt_hyp_1172 3
    rw [← Real.log_le_log_iff (mul_pos h_ne_zero_hyp_1368 h_le_hyp_4022) hq, Real.log_mul h_ne_zero_hyp_1368.ne' h_le_hyp_4022.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log h_norm_lt_hyp_98 h_step_hyp_8164
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left h_log_hyp_534 (by linarith)
      linarith
    have h_log_lt_hyp_62 : 0 ≤ Real.log q₀ := Real.log_nonneg polynomial_rings_eq_lem_774
    have h_step_hyp_56588 : Real.log lo ≤ t ^ 2 := by linarith
    have h_le_hyp_604 : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 matrix_linear_exists_lem_1318
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn h_log_lt_hyp_62
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have h_step_hyp_8388 : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt h_step_hyp_8388
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← matrix_linear_prop_lem_1010]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [h_le_hyp_1836]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have matrix_linear_eq_lem_9940 : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have h_step_hyp_48100 : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ coreArithmeticDef_2394 d q₀ x a := by
    rw [IsConvexMeasureExistsPred82]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)) h_le_hyp_938
  have h_step_hyp_13094 : ((q₀ : ℝ) ^ 2) ^ d ≤ coreArithmeticDef_2394 d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)) h_exp_le_hyp_120
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ coreArithmeticDef_2394 d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.abs_le_lem_2432 d
    have has_deriv_eq_lem_62 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans has_deriv_eq_lem_62 (pow_le_pow_left₀ (by norm_num) h_le_hyp_12590 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)
      _ ≤ coreArithmeticDef_2394 d q₀ x a := h_exp_le_hyp_120
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ coreArithmeticDef_2394 d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos h_norm_lt_hyp_98 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)
    linarith
  refine ⟨hE, by linarith, h_step_hyp_54742, by linarith, by linarith, by linarith, h_le_hyp_6440, by linarith, hxq, h_step_hyp_48100, h_step_hyp_13094,
    h12, h13, hlast⟩

end ArtinDedekindLSeries.ArtinGaloisNs3036
