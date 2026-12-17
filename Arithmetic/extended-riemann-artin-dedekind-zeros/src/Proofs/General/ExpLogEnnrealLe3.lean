module

public import Proofs.Measure.MeasurableMeasureIntegral70

@[expose] public section

namespace aux_sym_10207

theorem exp_le_lem_188 {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem ennreal_le_lem_25 {κ : ℝ} (hκ : 0 < κ) (A aux_sym_9729 : ℝ) (hA : 0 ≤ A) : ∃ aux_sym_9724 : ℝ, 0 < aux_sym_9724 ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (aux_sym_9729 * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (aux_sym_9724 / 4 * B ^ 2) + 2 * ENNReal.ofReal (aux_sym_9724 / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max aux_sym_9729 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have h_step_30092 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have aux_sym_4074 : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' aux_sym_5944 hZ' => ?_⟩
  have aux_sym_4104 : 0 ≤ B ^ 2 := sq_nonneg B
  have h_step_28710 : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact aux_sym_5944.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_4104))
  have h_step_23153 : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have h_step_18356 : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul h_step_28710 h_step_23153 h_step_18356 (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA h_step_30092.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK h_step_30092.le
    have aux_sym_10106 : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 aux_sym_4104

theorem log_le_lem_702 {κ : ℝ} (hκ : 0 < κ) (aux_sym_9729 A C1 aux_sym_2031 : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ aux_sym_8380 : ℝ, 1 ≤ aux_sym_8380 ∧ ∀ T : ℝ, aux_sym_8380 ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * aux_sym_9729 * (logDef_16 (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + aux_sym_2031 * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * logDef_16 (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have aux_sym_6142 : 0 < k := by positivity
  set h_step_43083 := (|A| * |C1| + 3) / k + 3 with h_step_14704
  have h_step_35113 : 3 ≤ h_step_43083 := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have h_step_22207 : |A| * |C1| * h_step_43083 + 3 ≤ k * h_step_43083 ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * h_step_43083 := by
      rw [h_step_14704, mul_add, mul_div_cancel₀ _ aux_sym_6142.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h_step_43083)
    nlinarith
  have h_step_33218 : 5 < Real.exp h_step_43083 := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ h_step_43083 by linarith)
    nlinarith
  have aux_sym_8036 : Real.exp h_step_43083 - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp h_step_43083 - 1)) with hε
  have h_step_49640 : 0 < ε := by
    have : 0 < Real.exp h_step_43083 - 1 := by linarith
    positivity
  have h_step_12429 : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp h_step_43083 := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = h_step_43083 := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp h_step_43083) with hδ
  have h_step_4630 : 0 < δ := by positivity
  set M := |c * aux_sym_9729| * (h_step_43083 + 1) + |A| * (1 + |C1|) + |aux_sym_2031| with hM
  have aux_sym_7333 : 0 ≤ M := by positivity
  refine ⟨ε, h_step_49640, h_step_12429, δ, h_step_4630, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have h_step_41466 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with h_step_4638
  have h_step_73 : T / u0 = 1 / (2 * ε) := by
    rw [h_step_4638]
    field_simp
  have hB : logDef_16 u0 T = u0 * h_step_43083 := by
    unfold logDef_16
    rw [h_step_73, hL]
  rw [hB, hL, he1]
  have h_step_44778 : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp h_step_43083 = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have h_step_47924 : A * (u0 ^ 2 * (δ * Real.exp h_step_43083)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * aux_sym_9729 * (u0 * h_step_43083 + u0) ≤ |c * aux_sym_9729| * ((h_step_43083 + 1) * u0) := by
    rw [show c * aux_sym_9729 * (u0 * h_step_43083 + u0) = c * aux_sym_9729 * ((h_step_43083 + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * h_step_43083)) ≤ |A| * (u0 ^ 2 * (|C1| * h_step_43083)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have aux_sym_5044 : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have aux_sym_9466 : aux_sym_2031 * u0 ≤ |aux_sym_2031| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have aux_sym_969 : (|A| * |C1| * h_step_43083 + 3) * u0 ^ 2 ≤ k * (u0 * h_step_43083) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_22207 (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have aux_sym_10106 : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le h_step_44778 h_step_44778
    linarith
  linarith

end aux_sym_10207
