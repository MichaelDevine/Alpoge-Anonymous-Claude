module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Proofs.CoreArithmetic.ConvexMeasureNs374SumLe272
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

set_option maxHeartbeats 800000 in
theorem log_exp_abs_le_lem_16 {R : ℕ} {Δ ε T c1 C1 δ : ℝ} (h_le_hyp_10234 : 0 < Δ) (h_abs_le_hyp_96 : Δ ≤ 1 / 4) (hε0 : 0 < ε)
    (h_step_hyp_14102 : ε < 1 / 8) (hu0 : 1 ≤ 2 * ε * T) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hRT : (R : ℝ) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, 730 * Δ ^ 2 / c1 ^ 2 *
        ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
          ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1) ≤
      6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
        δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  have hT : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith
  have h_eq_hyp_1282 : ((R : ℝ) - 1) * Δ ≤ T := by
    have : ((R : ℝ) - 1) * Δ = R * Δ - Δ := by ring
    linarith
  have h_step_hyp_98 : T / (2 * ε * T) = 1 / (2 * ε) := by
    field_simp
  have h_le_hyp_3742 : 2 * ε * T ≤ T / 4 := by
    have := mul_lt_mul_of_pos_right h_step_hyp_14102 hT
    linarith
  have finrank_le_lem_260 := sum_le_lem_1016 (u0 := 2 * ε * T) (by linarith) h_le_hyp_10234 hT.le h_eq_hyp_1282
  have hsq := sum_le_lem_28 (u0 := 2 * ε * T) (by linarith) h_le_hyp_10234 R
  have artin_galois_eq_lem_7136 := exp_card_le_of_abs_lem h_le_hyp_10234 R
  rw [logDef_12, h_step_hyp_98] at finrank_le_lem_260
  set u0 := 2 * ε * T with h_step_hyp_5278
  set M := 1 + 1 / (2 * ε) with h_step_hyp_22732
  set l := Real.log M with h_step_hyp_316
  set A := |C1| with h_step_hyp_60346
  set L := Real.log (2 / ε) with h_log_abs_hyp_20
  set p := Real.exp (-(ε * T)) with h_step_hyp_13888
  clear_value u0 M l A L p
  have h_lt_hyp_1450 : 0 < u0 := by linarith
  have hA : 0 ≤ A := by
    rw [h_step_hyp_60346]
    exact abs_nonneg _
  have hinv : 4 < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_step_hyp_43756 : 5 < M := by
    rw [h_step_hyp_22732]
    linarith
  have h_lt_hyp_2154 : 0 < M := by linarith
  have val_fld_1682 : 1 ≤ l := by
    have : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) this
      _ = l := h_step_hyp_316.symm
  have hL2 : L ≤ 2 * l := by
    have h1 : 2 / ε ≤ M ^ 2 := by
      have : 2 / ε = 4 * (1 / (2 * ε)) := by
        field_simp
        norm_num
      rw [this, h_step_hyp_22732]
      nlinarith [sq_nonneg (1 / (2 * ε) - 1)]
    calc L = Real.log (2 / ε) := h_log_abs_hyp_20
      _ ≤ Real.log (M ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * l := by
        rw [Real.log_pow, h_step_hyp_316]
        push_cast
        ring
  have h_le_hyp_4022 : 0 ≤ L := by
    rw [h_log_abs_hyp_20]
    exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have h_log_lt_hyp_24 : ε * L ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / ε by positivity)
    have h2 : ε * (2 / ε) = 2 := by field_simp
    rw [← h_log_abs_hyp_20] at h1
    nlinarith
  have h_step_hyp_10942 : T ≤ u0 * M := by
    have : u0 * M = 2 * ε * T + T := by
      rw [h_step_hyp_5278, h_step_hyp_22732]
      field_simp
    rw [this]
    nlinarith
  have hp1 : p ≤ 1 := by
    rw [h_step_hyp_13888]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 < p := by
    rw [h_step_hyp_13888]
    exact Real.exp_pos _
  have hxp : ε * T * p ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * T)
    have h2 : Real.exp (ε * T) * p = 1 := by
      rw [h_step_hyp_13888, ← Real.exp_add]
      simp
    nlinarith
  have h_le_hyp_5256 : Δ ≤ 1 := by linarith
  have h_abs_hyp_36 : ∀ r ∈ Finset.range R,
      730 * Δ ^ 2 / c1 ^ 2 * ((u0 / (u0 + r * Δ)) ^ 2 + ε * p * Real.exp (-((r : ℝ) * Δ / 2))) *
        (A * ((u0 + r * Δ) / 2 + L) + δ * T + 1) ≤
      730 / c1 ^ 2 * (A * u0 / 2 * (Δ * (u0 / (u0 + r * Δ))) +
        (A * L + δ * T + 1) * (Δ * (u0 / (u0 + r * Δ)) ^ 2) +
        (3 * A + δ + 1) * (Δ * Real.exp (-((r : ℝ) * Δ / 2)))) := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hr
    have h_le_hyp_15124 : (r : ℝ) * Δ + Δ ≤ T := by
      have := mul_le_mul_of_nonneg_right hr' h_le_hyp_10234.le
      have h2 : ((r : ℝ) + 1) * Δ = r * Δ + Δ := by ring
      linarith
    have h_ne_zero_hyp_2016 : 0 ≤ (r : ℝ) * Δ := by positivity
    set x := (r : ℝ) * Δ with h_step_hyp_6264
    set b := u0 / (u0 + x) with h_step_hyp_54758
    set q := Real.exp (-(x / 2)) with h_step_hyp_4582
    have polynomial_rings_eq_lem_496 : 0 ≤ b := by positivity
    have polynomial_rings_eq_lem_1442 : 0 ≤ q := (Real.exp_pos _).le
    have hbx : b ^ 2 * (u0 + x) = u0 * b := by
      have : u0 + x ≠ 0 := by positivity
      rw [h_step_hyp_54758]
      field_simp
    clear_value x b q
    have hK0 : 0 ≤ A * ((u0 + x) / 2 + L) + δ * T + 1 := by
      have := mul_nonneg hA (show 0 ≤ (u0 + x) / 2 + L by linarith)
      have := mul_nonneg hδ hT.le
      linarith
    have h_step_hyp_9670 : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1) ≤ 3 * A + δ + 1 := by
      have h1 : (u0 + x) / 2 ≤ T := by linarith
      have hεp : 0 ≤ ε * p := mul_nonneg hε0.le hp0.le
      have h2 : ε * p * ((u0 + x) / 2) ≤ 1 := by
        calc ε * p * ((u0 + x) / 2) ≤ ε * p * T := mul_le_mul_of_nonneg_left h1 hεp
          _ = ε * T * p := by ring
          _ ≤ 1 := hxp
      have h3 : ε * p * L ≤ 2 := by
        have : 0 ≤ ε * L := mul_nonneg hε0.le h_le_hyp_4022
        calc ε * p * L = p * (ε * L) := by ring
          _ ≤ 1 * (ε * L) := mul_le_mul_of_nonneg_right hp1 this
          _ ≤ 2 := by linarith
      have h4 : ε * p * (δ * T) ≤ δ := by
        calc ε * p * (δ * T) = δ * (ε * T * p) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hxp hδ
          _ = δ := by ring
      have h5 : ε * p ≤ 1 := by
        calc ε * p ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε0.le
          _ ≤ 1 := by linarith
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h2 hA
      have h7 := mul_le_mul_of_nonneg_left h3 hA
      have : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)
          = A * (ε * p * ((u0 + x) / 2)) + A * (ε * p * L) + ε * p * (δ * T) + ε * p := by ring
      rw [this]
      linarith
    have IsConvexMeasureExistsPred82 : 0 ≤ (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1) :=
      mul_nonneg (by positivity) hK0
    have key : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
        A * u0 / 2 * (Δ * b) + (A * L + δ * T + 1) * (Δ * b ^ 2) + (3 * A + δ + 1) * (Δ * q) := by
      have h0 := mul_le_mul_of_nonneg_right h_le_hyp_5256 (mul_nonneg h_le_hyp_10234.le IsConvexMeasureExistsPred82)
      have h1 : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
          Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by
        calc Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))
            = Δ * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by ring
          _ ≤ 1 * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := h0
          _ = _ := one_mul _
      have h2 : Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) =
          A * Δ / 2 * (b ^ 2 * (u0 + x)) + (A * L + δ * T + 1) * (Δ * b ^ 2) +
            Δ * q * (ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left h_step_hyp_9670 (show 0 ≤ Δ * q by positivity)
      rw [hbx] at h2
      have h4 : A * Δ / 2 * (u0 * b) = A * u0 / 2 * (Δ * b) := by ring
      have h5 : Δ * q * (3 * A + δ + 1) = (3 * A + δ + 1) * (Δ * q) := by ring
      linarith
    calc 730 * Δ ^ 2 / c1 ^ 2 * (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)
        = 730 / c1 ^ 2 * (Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
  have hsum := Finset.sum_le_sum h_abs_hyp_36
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hc : 0 ≤ 730 / c1 ^ 2 := by positivity
  rw [show 6570 / c1 ^ 2 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0) =
    730 / c1 ^ 2 * (9 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have norm_le_lem_26 : 0 ≤ A * L + δ * T + 1 := by
    have := mul_nonneg hA h_le_hyp_4022
    have := mul_nonneg hδ hT.le
    linarith
  have hc3 : 0 ≤ 3 * A + δ + 1 := by linarith
  have t1 := mul_le_mul_of_nonneg_left finrank_le_lem_260 (show 0 ≤ A * u0 / 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left hsq norm_le_lem_26
  have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_7136 hc3
  rw [Finset.mul_sum] at t1 t2 matrix_linear_le_lem_2088
  refine le_trans (add_le_add (add_le_add t1 t2) matrix_linear_le_lem_2088) ?_
  have h_ne_zero_hyp_608 : 0 ≤ l := by linarith
  have hul : u0 ≤ u0 * l := le_mul_of_one_le_right h_lt_hyp_1450.le val_fld_1682
  have hs1 : Δ + u0 * l ≤ 5 / 4 * (u0 * l) := by linarith
  have u1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ A * u0 / 2 by positivity)
  have h_le_hyp_11758 : A * L ≤ A * (2 * l) := mul_le_mul_of_nonneg_left hL2 hA
  have h_mem_hyp_3950 : δ * T ≤ δ * (u0 * M) := mul_le_mul_of_nonneg_left h_step_hyp_10942 hδ
  have det_eq_lem_132 : Δ + u0 ≤ 5 / 4 * u0 := by linarith
  have h_le_hyp_11460 : 0 ≤ A * (2 * l) + δ * (u0 * M) + 1 := by
    have := mul_nonneg hA (show 0 ≤ 2 * l by linarith)
    have := mul_nonneg hδ (mul_nonneg h_lt_hyp_1450.le h_lt_hyp_2154.le)
    linarith
  have core_arithmetic_eq_lem_20322 : (A * L + δ * T + 1) * (Δ + u0) ≤ (A * (2 * l) + δ * (u0 * M) + 1) * (5 / 4 * u0) :=
    mul_le_mul (by linarith) det_eq_lem_132 (by linarith) h_le_hyp_11460
  have wittMvpolyPolyDef_84 : (3 * A + δ + 1) * (Δ + 2) ≤ (3 * A + δ + 1) * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hu2 : u0 ≤ u0 ^ 2 := by
    calc u0 = u0 * 1 := (mul_one _).symm
      _ ≤ u0 * u0 := mul_le_mul_of_nonneg_left hu0 h_lt_hyp_1450.le
      _ = u0 ^ 2 := (sq u0).symm
  have h_lt_hyp_954 : 1 ≤ u0 ^ 2 := by linarith
  have f1 : A * l * u0 ≤ A * l * u0 ^ 2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA h_ne_zero_hyp_608)
  have f2 : A ≤ A * u0 := le_mul_of_one_le_right hA hu0
  have h_le_hyp_156 : u0 ^ 2 ≤ u0 ^ 2 * M := le_mul_of_one_le_right (by positivity) (by linarith)
  have h_le_hyp_13124 : 1 ≤ u0 ^ 2 * M := by linarith
  have linear_recurrence_eq_lem_228 : δ ≤ δ * (u0 ^ 2 * M) := le_mul_of_one_le_right hδ h_le_hyp_13124
  have linear_recurrence_eq_lem_836 : 0 ≤ A * l * u0 ^ 2 := by positivity
  have linear_recurrence_eq_lem_360 : 0 ≤ δ * (u0 ^ 2 * M) := by positivity
  have linear_recurrence_iff_lem_14 : 0 ≤ A * u0 := by positivity
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs374
