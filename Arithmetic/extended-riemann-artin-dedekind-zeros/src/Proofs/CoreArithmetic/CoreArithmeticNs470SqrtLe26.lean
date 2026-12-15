module

public import Mathlib

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470

theorem sqrt_le_lem_26 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem sqrt_le_lem_156 {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

theorem core_arithmetic_le_lem_4210 {k : ℕ} (hk : 1 ≤ k) {t P P' E₁ E₂ η' CoreArithmeticNs3758 : ℝ} (ht : 0 ≤ t) (hP' : 0 ≤ P')
    (h_eq_hyp_7050 : P' ≤ P) (h_step_hyp_23638 : 0 ≤ E₁) (h_step_hyp_29610 : 0 ≤ E₂) (hη : 0 ≤ η') (polynomial_rings_le_of_mvpoly_poly_lem_152 : k * t * (P' - E₂) ≤ η')
    (h_subset_hyp_210 : CoreArithmeticNs3758 ≤ (k * (t * (P + E₁)) - η') * η' + (k * (t * (P + E₁)) - η') ^ 2 / (2 * k)) :
    CoreArithmeticNs3758 ≤ (k * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 + (k * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ P := hP'.trans h_eq_hyp_7050
  have h_ne_zero_hyp_608 : 0 ≤ (k : ℝ) * t := by positivity
  have h_poly_hyp_12 : (k : ℝ) * (t * (P + E₁)) = k * t * (P + E₁) := by ring
  rw [h_poly_hyp_12] at h_subset_hyp_210
  have h_step_hyp_61424 : 0 ≤ (k : ℝ) * t * (P + E₁) := by positivity
  rcases le_or_gt ((k : ℝ) * t * (P + E₁)) η' with h | h
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ 0 := by
      have e : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) =
          ((k : ℝ) * t * (P + E₁) - η') * ((2 * k - 1) * η' + k * t * (P + E₁)) / (2 * k) := by
        field_simp
        ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 ≤ (2 * (k : ℝ) - 1) * η' := mul_nonneg (by linarith) hη
      linarith
    have h2 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 := by
      have : 0 ≤ P ^ 2 - P' ^ 2 := by nlinarith
      positivity
    have h3 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by positivity
    linarith
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ ((k : ℝ) * t * (P + E₁) - η') ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h3 : ((k : ℝ) * t) ^ 2 * (P' ^ 2 - 2 * P * E₂) ≤ η' ^ 2 := by
      rcases le_or_gt E₂ P' with h4 | h4
      · have h5 : 0 ≤ (k : ℝ) * t * (P' - E₂) := mul_nonneg h_ne_zero_hyp_608 (by linarith)
        have core_arithmetic_eq_lem_23628 : ((k : ℝ) * t * (P' - E₂)) ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ h5 polynomial_rings_le_of_mvpoly_poly_lem_152 2
        have h7 : P' ^ 2 - 2 * P * E₂ ≤ (P' - E₂) ^ 2 := by nlinarith
        have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith
      · have h7 : P' ^ 2 - 2 * P * E₂ ≤ 0 := by nlinarith
        have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith [sq_nonneg η']
    have h_eq_hyp_32 : ((k : ℝ) * t * (P + E₁)) ^ 2 = ((k : ℝ) * t) ^ 2 * (P + E₁) ^ 2 := by ring
    nlinarith

theorem sqrt_le_lem_6 {S S' : ℝ} (complex_analytic_lt_lem_12 : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') :
    Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 ≤ max 0 (S - S') := by
  rcases le_or_gt 0 S' with hS' | hS'
  · rcases le_or_gt 0 S with hS | hS
    · rw [Real.sq_sqrt hS, Real.sq_sqrt hS']
      exact le_max_right _ _
    · rw [Real.sqrt_eq_zero'.2 hS.le, Real.sq_sqrt hS']
      calc (0 : ℝ) ^ 2 - S' ≤ 0 := by nlinarith
        _ ≤ max 0 (S - S') := le_max_left _ _
  · have h0 : Real.sqrt S' = 0 := Real.sqrt_eq_zero'.2 hS'.le
    have h1 : Real.sqrt S = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    calc Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 = 0 := by rw [h0, h1]; ring
      _ ≤ max 0 (S - S') := le_max_left _ _

theorem sqrt_le_lem_86 {k : ℕ} (hk : 1 ≤ k) {t S S' E₁ E₂ η' CoreArithmeticNs3758 Q : ℝ} (ht : 0 ≤ t) (h_step_hyp_23638 : 0 ≤ E₁)
    (h_step_hyp_29610 : 0 ≤ E₂) (hη : 0 ≤ η') (polynomial_rings_le_of_mvpoly_poly_lem_152 : k * t * (Real.sqrt S' - E₂) ≤ η')
    (h_subset_hyp_210 : CoreArithmeticNs3758 ≤ (k * (t * (Real.sqrt S + E₁)) - η') * η' + (k * (t * (Real.sqrt S + E₁)) - η') ^ 2 / (2 * k))
    (complex_analytic_lt_lem_12 : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S)
    (h_step_hyp_9926 : k * t * (S - S') / 2 ≤ Q) (hQ : 0 ≤ Q) :
    CoreArithmeticNs3758 ≤ k * t * Q + (k * t) ^ 2 * (Real.sqrt S * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have h1 := core_arithmetic_le_lem_4210 hk ht (Real.sqrt_nonneg _) hle h_step_hyp_23638 h_step_hyp_29610 hη polynomial_rings_le_of_mvpoly_poly_lem_152 h_subset_hyp_210
  have h2 := sqrt_le_lem_6 complex_analytic_lt_lem_12
  have hl : 0 ≤ (k : ℝ) * t := by positivity
  have h4 : (k : ℝ) * t * max 0 (S - S') / 2 ≤ Q := by
    rcases le_total (S - S') 0 with h | h
    · rw [max_eq_left h]; simpa using hQ
    · rw [max_eq_right h]; exact h_step_hyp_9926
  have h3 : ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2 ≤ k * t * Q := by
    calc ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2
        ≤ ((k : ℝ) * t) ^ 2 * max 0 (S - S') / 2 := by gcongr
      _ = k * t * ((k * t) * max 0 (S - S') / 2) := by ring
      _ ≤ k * t * Q := by gcongr
  linarith

theorem core_arithmetic_eq_lem_21110 {q M k' T h ϖ t s : ℝ} (hk' : k' ≠ 0) (hT : T ≠ 0) :
    q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k' =
      q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T)) := by
  field_simp
  ring

theorem core_arithmetic_le_lem_4494 {u k' h : ℝ} (hu : 0 < u) (h_le_hyp_2688 : u ^ 30 / 4 ≤ k') :
    h ^ 2 / k' ≤ (2 * h / u ^ 15) ^ 2 := by
  have h_lt_hyp_1866 : 0 < k' := lt_of_lt_of_le (by positivity) h_le_hyp_2688
  calc h ^ 2 / k' ≤ h ^ 2 / (u ^ 30 / 4) := div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) h_le_hyp_2688
    _ = (2 * h / u ^ 15) ^ 2 := by field_simp; ring

theorem core_arithmetic_le_lem_4000 {u M k' T t s : ℝ} (hu1 : 1 ≤ u) (h_det_hyp_42 : M ≤ u ^ 3) (h_lt_hyp_1866 : 0 ≤ k')
    (h_le_hyp_10986 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (primeSpectrumIdealPrimeDef : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    M * k' * s ^ 3 + k' * t ^ 2 / T ≤ (2 * t / u ^ 50) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e1 : M * k' * s ^ 3 ≤ t ^ 2 / u ^ 100 := by
    rw [le_div_iff₀ (by positivity), primeSpectrumIdealPrimeDef]
    have hMk : M * k' ≤ u ^ 33 := by
      calc M * k' ≤ u ^ 3 * u ^ 30 := mul_le_mul h_det_hyp_42 h_le_hyp_10986 h_lt_hyp_1866 (by positivity)
        _ = u ^ 33 := by ring
    have h_le_hyp_14228 : u ^ 133 ≤ s := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hs
    calc M * k' * s ^ 3 * u ^ 100 = (M * k') * u ^ 100 * s ^ 3 := by ring
      _ ≤ u ^ 33 * u ^ 100 * s ^ 3 := by gcongr
      _ = u ^ 133 * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
  have e2 : k' * t ^ 2 / T ≤ t ^ 2 / u ^ 100 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k' * t ^ 2 * u ^ 100 ≤ u ^ 30 * t ^ 2 * u ^ 100 := by gcongr
      _ = t ^ 2 * u ^ 130 := by ring
      _ ≤ t ^ 2 * u ^ 3000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have matrix_linear_eq_lem_9940 : (2 * t / u ^ 50) ^ 2 = 4 * (t ^ 2 / u ^ 100) := by field_simp; ring
  have matrix_linear_eq_lem_662 : 0 ≤ t ^ 2 / u ^ 100 := by positivity
  rw [matrix_linear_eq_lem_9940]
  linarith

theorem norm_sum_le_lem_58 {X q M a₁ a₂ a₃ : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (prop_fld_1538 : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hX : X ≤ q * M * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) :
    Real.sqrt X ≤ Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃) := by
  have hsum : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (a₁ + a₂ + a₃) ^ 2 := by
    have := mul_nonneg h₁ h₂
    have := mul_nonneg h₁ h₃
    have := mul_nonneg h₂ h₃
    have e : (a₁ + a₂ + a₃) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by ring
    linarith
  have h_eq_hyp_1326 : X ≤ (Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt polynomial_rings_eq_lem_1442, Real.sq_sqrt prop_fld_1538]
    exact le_trans hX (mul_le_mul_of_nonneg_left hsum (mul_nonneg polynomial_rings_eq_lem_1442 prop_fld_1538))
  calc Real.sqrt X ≤ Real.sqrt ((Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2) := Real.sqrt_le_sqrt h_eq_hyp_1326
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_le_lem_12 {q k h ϖ t : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hϖ : 0 ≤ ϖ) (ht : 0 ≤ t) (h_le_hyp_2122 : q * k * ϖ ≤ 1)
    (hhk : 16 * h ≤ k * t) : Real.sqrt q * Real.sqrt (t * h * ϖ) ≤ t / 4 := by
  rw [← Real.sqrt_mul polynomial_rings_eq_lem_1442]
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg polynomial_rings_eq_lem_1442 ht) hϖ)
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h_le_hyp_2122 (sq_nonneg t)
  have e : q * (t * h * ϖ) ≤ (t / 4) ^ 2 := by
    have matrix_linear_eq_lem_8308 : q * t * ϖ * (k * t) = t ^ 2 * (q * k * ϖ) := by ring
    have core_arithmetic_eq_lem_18972 : q * t * ϖ * (16 * h) = 16 * (q * (t * h * ϖ)) := by ring
    have h_eq_hyp_5750 : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    linarith
  calc Real.sqrt (q * (t * h * ϖ)) ≤ Real.sqrt ((t / 4) ^ 2) := Real.sqrt_le_sqrt e
    _ = t / 4 := Real.sqrt_sq (by positivity)

theorem core_arithmetic_le_lem_4110 {u h t : ℝ} (hu1 : 1 ≤ u) (ht : 0 ≤ t) (hh : 16 * h ≤ u ^ 3 * t) :
    u * (2 * h / u ^ 15) ≤ t / 4 := by
  have hu0 : 0 < u := by linarith
  have e : u * (2 * h / u ^ 15) = 2 * u * h / u ^ 15 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * u)
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 4 ≤ 15)) ht
  have linear_recurrence_eq_lem_228 : 0 ≤ t * u ^ 15 := by positivity
  have linear_recurrence_eq_lem_836 : 2 * u * (u ^ 3 * t) = 2 * (t * u ^ 4) := by ring
  have linear_recurrence_eq_lem_360 : 2 * u * (16 * h) = 16 * (2 * u * h) := by ring
  linarith

theorem core_arithmetic_le_lem_776 {u t : ℝ} (hu : 100 ≤ u) (ht : 0 ≤ t) : u * (2 * t / u ^ 50) ≤ t / 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e : u * (2 * t / u ^ 50) = 2 * u * t / u ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 : 8 * u ≤ u ^ 2 := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 50)) ht
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_left f1 ht
  have linear_recurrence_eq_lem_836 : t * (8 * u) = 4 * (2 * u * t) := by ring
  linarith

theorem core_arithmetic_le_lem_5658 {u k h t : ℝ} (hu : 100 ≤ u) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hku : k ≤ u ^ 3) (h0 : 0 ≤ h) (ht : 0 ≤ t) :
    k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50) ≤ 2 * ((k * t + h) / u ^ 10) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h_step_hyp_10782 : k * (2 * h / u ^ 15) ≤ h / u ^ 10 := by
    have e : k * (2 * h / u ^ 15) = 2 * k * h / u ^ 15 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : 2 * u ^ 13 ≤ u ^ 15 := by
      have e2 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u ^ 2 by nlinarith) (pow_pos hu0 13).le
      linarith
    calc 2 * k * h * u ^ 10 ≤ 2 * u ^ 3 * h * u ^ 10 := by gcongr
      _ = h * (2 * u ^ 13) := by ring
      _ ≤ h * u ^ 15 := mul_le_mul_of_nonneg_left f1 h0
  have h_step_hyp_56550 : k * (2 * t / u ^ 50) ≤ 2 * k * t / u ^ 10 := by
    have e : k * (2 * t / u ^ 50) = 2 * k * t / u ^ 50 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  have hsplit : 2 * ((k * t + h) / u ^ 10) = h / u ^ 10 + 2 * k * t / u ^ 10 + h / u ^ 10 := by ring
  have h_log_height_hyp_38 : 0 ≤ h / u ^ 10 := by positivity
  linarith

theorem sqrt_le_lem_130 {q u M k k' T h ϖ t s : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (h_eq_hyp_3954 : q ≤ u) (h_le_hyp_2122 : q * k * ϖ ≤ 1)
    (hϖ : 0 ≤ ϖ) (hu : 100 ≤ u) (hM1 : 1 ≤ M) (h_det_hyp_42 : M ≤ u ^ 3) (schemes_curves_mem_lem_272 : 1 ≤ k) (hku : k ≤ u ^ 3)
    (h_le_hyp_2688 : u ^ 30 / 4 ≤ k') (h_le_hyp_10986 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (h0 : 0 ≤ h)
    (hhk : 16 * h ≤ k * t) (primeSpectrumIdealPrimeDef : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        t * Real.sqrt M ∧
      k * Real.sqrt M *
          Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [primeSpectrumIdealPrimeDef]; positivity
  have h_lt_hyp_1866 : 0 < k' := lt_of_lt_of_le (by positivity) h_le_hyp_2688
  have prop_fld_1538 : 0 ≤ M := by linarith
  have val_fld_2864 : T ≠ 0 := by rw [hT]; positivity
  rw [core_arithmetic_eq_lem_21110 h_lt_hyp_1866.ne' val_fld_2864]
  have hsq₁ : Real.sqrt (t * h * ϖ) ^ 2 = t * h * ϖ := Real.sq_sqrt (by positivity)
  have h2 := core_arithmetic_le_lem_4494 (h := h) hu0 h_le_hyp_2688
  have h3 := core_arithmetic_le_lem_4000 hu1 h_det_hyp_42 h_lt_hyp_1866.le h_le_hyp_10986 hT primeSpectrumIdealPrimeDef hs
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := norm_sum_le_lem_58 (X := q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T))) polynomial_rings_eq_lem_1442 prop_fld_1538
    (Real.sqrt_nonneg (t * h * ϖ)) (by positivity : 0 ≤ 2 * h / u ^ 15) (by positivity : 0 ≤ 2 * t / u ^ 50)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg polynomial_rings_eq_lem_1442 prop_fld_1538))
  have h_sqrt_le_hyp_30 : Real.sqrt q ≤ u := le_trans (Real.sqrt_le_sqrt h_eq_hyp_3954) (sqrt_le_lem_156 hu1)
  constructor
  · have abelianHeightsDef_260 := sqrt_le_lem_12 polynomial_rings_eq_lem_1442 hϖ matrix_linear_exists_lem_1318 h_le_hyp_2122 hhk
    have hh : 16 * h ≤ u ^ 3 * t := le_trans hhk (mul_le_mul_of_nonneg_right hku matrix_linear_exists_lem_1318)
    have complexAnalyticDef_38 := core_arithmetic_le_lem_4110 hu1 matrix_linear_exists_lem_1318 hh
    have complexAnalyticDef_128 := core_arithmetic_le_lem_776 hu matrix_linear_exists_lem_1318
    have h_le_hyp_10930 := mul_le_mul_of_nonneg_right h_sqrt_le_hyp_30 (by positivity : 0 ≤ 2 * h / u ^ 15)
    have h_le_hyp_3294 := mul_le_mul_of_nonneg_right h_sqrt_le_hyp_30 (by positivity : 0 ≤ 2 * t / u ^ 50)
    have complexAnalyticDef_66 : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) ≤ t := by
      have e : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) =
          Real.sqrt q * Real.sqrt (t * h * ϖ) + Real.sqrt q * (2 * h / u ^ 15) +
            Real.sqrt q * (2 * t / u ^ 50) := by ring
      have e2 : u * (2 * h / u ^ 15) = (2 * h / u ^ 15) * u := by ring
      have matrix_linear_eq_lem_9940 : u * (2 * t / u ^ 50) = (2 * t / u ^ 50) * u := by ring
      have matrix_linear_eq_lem_662 : Real.sqrt q * (2 * h / u ^ 15) = (2 * h / u ^ 15) * Real.sqrt q := by ring
      have matrix_linear_eq_lem_8308 : Real.sqrt q * (2 * t / u ^ 50) = (2 * t / u ^ 50) * Real.sqrt q := by ring
      linarith
    calc _ ≤ Real.sqrt q * Real.sqrt M * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) := witt_subspace_prop_of_mvpoly_poly_lem_138
      _ = Real.sqrt M * (Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := by ring
      _ ≤ Real.sqrt M * t := mul_le_mul_of_nonneg_left complexAnalyticDef_66 (Real.sqrt_nonneg _)
      _ = t * Real.sqrt M := by ring
  · have hk := core_arithmetic_le_lem_5658 hu (by linarith) hku h0 matrix_linear_exists_lem_1318
    have core_arithmetic_exists_lem_758 : 0 ≤ k * Real.sqrt M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc _ ≤ k * Real.sqrt M * (Real.sqrt q * Real.sqrt M *
            (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := mul_le_mul_of_nonneg_left witt_subspace_prop_of_mvpoly_poly_lem_138 core_arithmetic_exists_lem_758
      _ = Real.sqrt q * (Real.sqrt M * Real.sqrt M) *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by ring
      _ = Real.sqrt q * M *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by
          rw [Real.mul_self_sqrt prop_fld_1538]
      _ ≤ Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) prop_fld_1538)
          linarith

theorem convex_measure_eq_lem_6668 {R₀ k L Y e₁ e₂ b w τ : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hY : 0 ≤ Y) (hw : 0 ≤ w)
    (he₁ : e₁ ≤ w) (he₂ : e₂ ≤ w) (hb : b ≤ w + 1) (hτ : R₀ * k ^ 2 * L ≤ τ) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ ≤ 40 * τ * (Y + w + 1) := by
  have hF : 0 ≤ R₀ * k ^ 2 * L := by positivity
  have h0 : 12 * (2 * (Y + e₁) + b) + 4 * e₂ ≤ 40 * (Y + w + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hF
  have h2 := mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ 40 * (Y + w + 1))
  have e1 : R₀ * k ^ 2 * L * (12 * (2 * (Y + e₁) + b) + 4 * e₂) =
      12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ := by ring
  have e2 : τ * (40 * (Y + w + 1)) = 40 * τ * (Y + w + 1) := by ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470
