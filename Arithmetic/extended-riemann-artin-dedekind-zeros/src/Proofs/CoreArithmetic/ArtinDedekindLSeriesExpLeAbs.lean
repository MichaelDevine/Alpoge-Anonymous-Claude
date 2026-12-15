module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42

@[expose] public section

namespace ArtinDedekindLSeries

theorem exp_le_of_abs_lem {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem core_arithmetic_le_lem_6110 {κ : ℝ} (hκ : 0 < κ) (A CoreArithmeticNs3552 : ℝ) (hA : 0 ≤ A) : ∃ IsCoreArithmeticExistsPred468 : ℝ, 0 < IsCoreArithmeticExistsPred468 ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (CoreArithmeticNs3552 * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (IsCoreArithmeticExistsPred468 / 4 * B ^ 2) + 2 * ENNReal.ofReal (IsCoreArithmeticExistsPred468 / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max CoreArithmeticNs3552 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have h_lt_hyp_1232 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have det_eq_lem_132 : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' IsConvexMeasureExistsPred82 hZ' => ?_⟩
  have val_fld_2436 : 0 ≤ B ^ 2 := sq_nonneg B
  have h_step_hyp_32580 : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact IsConvexMeasureExistsPred82.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) val_fld_2436))
  have h_le_hyp_6450 : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have h_step_hyp_20744 : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul h_step_hyp_32580 h_le_hyp_6450 h_step_hyp_20744 (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA h_lt_hyp_1232.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK h_lt_hyp_1232.le
    have core_arithmetic_eq_lem_23628 : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 val_fld_2436

theorem log_abs_le_lem_164 {κ : ℝ} (hκ : 0 < κ) (CoreArithmeticNs3552 A C1 CoreArithmeticNs816 : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ MatrixLinearNs2180 : ℝ, 1 ≤ MatrixLinearNs2180 ∧ ∀ T : ℝ, MatrixLinearNs2180 ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * CoreArithmeticNs3552 * (logDef_12 (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + CoreArithmeticNs816 * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * logDef_12 (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have core_arithmetic_exists_lem_758 : 0 < k := by positivity
  set h_eq_hyp_7516 := (|A| * |C1| + 3) / k + 3 with h_le_hyp_4022
  have h_le_hyp_9858 : 3 ≤ h_eq_hyp_7516 := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have h_lt_hyp_880 : |A| * |C1| * h_eq_hyp_7516 + 3 ≤ k * h_eq_hyp_7516 ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * h_eq_hyp_7516 := by
      rw [h_le_hyp_4022, mul_add, mul_div_cancel₀ _ core_arithmetic_exists_lem_758.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h_eq_hyp_7516)
    nlinarith
  have h_exp_hyp_92 : 5 < Real.exp h_eq_hyp_7516 := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ h_eq_hyp_7516 by linarith)
    nlinarith
  have coeff_ne_zero_of_val_lem : Real.exp h_eq_hyp_7516 - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp h_eq_hyp_7516 - 1)) with hε
  have h_lt_hyp_2054 : 0 < ε := by
    have : 0 < Real.exp h_eq_hyp_7516 - 1 := by linarith
    positivity
  have h_step_hyp_14102 : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp h_eq_hyp_7516 := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = h_eq_hyp_7516 := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp h_eq_hyp_7516) with hδ
  have h_lt_hyp_178 : 0 < δ := by positivity
  set M := |c * CoreArithmeticNs3552| * (h_eq_hyp_7516 + 1) + |A| * (1 + |C1|) + |CoreArithmeticNs816| with hM
  have prop_fld_1538 : 0 ≤ M := by positivity
  refine ⟨ε, h_lt_hyp_2054, h_step_hyp_14102, δ, h_lt_hyp_178, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have h_lt_hyp_1728 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with h_step_hyp_5278
  have h_step_hyp_98 : T / u0 = 1 / (2 * ε) := by
    rw [h_step_hyp_5278]
    field_simp
  have hB : logDef_12 u0 T = u0 * h_eq_hyp_7516 := by
    unfold logDef_12
    rw [h_step_hyp_98, hL]
  rw [hB, hL, he1]
  have h_witt_eq_hyp_10 : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp h_eq_hyp_7516 = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have h_exp_hyp_160 : A * (u0 ^ 2 * (δ * Real.exp h_eq_hyp_7516)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * CoreArithmeticNs3552 * (u0 * h_eq_hyp_7516 + u0) ≤ |c * CoreArithmeticNs3552| * ((h_eq_hyp_7516 + 1) * u0) := by
    rw [show c * CoreArithmeticNs3552 * (u0 * h_eq_hyp_7516 + u0) = c * CoreArithmeticNs3552 * ((h_eq_hyp_7516 + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * h_eq_hyp_7516)) ≤ |A| * (u0 ^ 2 * (|C1| * h_eq_hyp_7516)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have val_fld_2980 : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have val_fld_5760 : CoreArithmeticNs816 * u0 ≤ |CoreArithmeticNs816| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have core_arithmetic_eq_lem_1694 : (|A| * |C1| * h_eq_hyp_7516 + 3) * u0 ^ 2 ≤ k * (u0 * h_eq_hyp_7516) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_lt_hyp_880 (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have core_arithmetic_eq_lem_23628 : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le h_witt_eq_hyp_10 h_witt_eq_hyp_10
    linarith
  linarith

end ArtinDedekindLSeries
