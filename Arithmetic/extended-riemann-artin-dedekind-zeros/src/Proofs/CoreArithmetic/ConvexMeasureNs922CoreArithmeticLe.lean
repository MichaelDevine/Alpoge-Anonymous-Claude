module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922

open AnalyticZeroFree

theorem core_arithmetic_le_lem_936 (A : ℕ) : ∃ c : ℕ, ∀ (sc : CoreArithmeticNs3364) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r h_le_hyp_2382 hΘ prop_fld_1586
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have norm_le_lem_26 : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have h_eq_hyp_1426 : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, norm_le_lem_26, hc3, h_eq_hyp_1426]
  set Q := (Θ ^ A)⁻¹ with hQ
  have h_ne_zero_hyp_604 : 0 < Q := inv_pos.2 (pow_pos h_le_hyp_6660 A)
  have h_step_hyp_23492 : (0 : ℝ) < Θ ^ 4 := pow_pos h_le_hyp_6660 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 h_step_hyp_23492
  have h_step_hyp_36694 : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have h_le_hyp_11026 : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ h_le_hyp_6660 (by norm_num)]; simpa using hΘ
    have hQ' := h_ne_zero_hyp_604.le
    rw [hQ] at hQ'
    nlinarith
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ Q * u := by
    have h_mem_hyp_1064 : Θ ^ (81 * (A + 4)) ≤ sc.T := prop_fld_1586
    unfold ConvexMeasureNs1482.tendstoDef
    have h_exp_le_hyp_78 : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [h_exp_le_hyp_78]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_le_hyp_6660 _) h_mem_hyp_1064 (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le, ← Real.rpow_natCast, ← Real.rpow_neg h_le_hyp_6660.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_57098 : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_le_hyp_6660.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul h_sum_hyp_8 h_step_hyp_57098 hs1 (mul_nonneg h_ne_zero_hyp_604.le hu0.le)
    have h' : 10 * (r : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg h_step_hyp_51018 hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left h_step_hyp_36694 (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ val_fld_5822 hce
    rw [he, inv_mul_le_iff₀ (pow_pos val_fld_2864 ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 val_fld_2864.le)
  have h_step_hyp_53286 : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    exact inv_anti₀ (pow_pos h_le_hyp_6660 _) (h1.trans prop_fld_1586)
  have det_eq_lem_132 : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg h_ne_zero_hyp_604.le hu0.le)]
    have norm_le_lem_480 : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have h_le_hyp_14606 : 0 ≤ sc.e * sc.T := mul_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (h_ideal_eq_hyp_18.trans h_step_hyp_53286) norm_le_lem_480 (by linarith) (inv_nonneg.2 (pow_pos h_le_hyp_6660 _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have matrix_linear_le_lem_2088 : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left det_eq_lem_132 (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul h_le_hyp_2382 (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left h_le_hyp_11026 (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922
