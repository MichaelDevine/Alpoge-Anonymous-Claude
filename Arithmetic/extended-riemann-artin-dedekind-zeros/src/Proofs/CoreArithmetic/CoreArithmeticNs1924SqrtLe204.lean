module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs1924

open ArtinDedekindLSeries.TensorLiouvilleNs168

theorem sqrt_le_lem_204 {MatrixLinearNs356 C' Θ h r R N lq h_le_hyp_13528 : ℝ} {CoreArithmeticNs286 : ℕ} (h_step_hyp_44032 : 1 ≤ MatrixLinearNs356) (hC' : MatrixLinearNs356 ≤ C') (hΘ : 100 ≤ Θ)
    (hh : 1 ≤ h) (hr0 : 0 ≤ r) (hr : r ≤ Θ) (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ Θ) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * Θ ^ 2)
    (h_log_lt_hyp_62 : 0 ≤ lq) (hlq : lq ≤ Θ) (h_ne_zero_hyp_1346 : 0 ≤ h_le_hyp_13528) (h_norm_hyp_30 : h_le_hyp_13528 ≤ Θ) (h_le_hyp_8984 : 2 / 5 * h * C' * Θ ^ 6 ≤ CoreArithmeticNs286)
    (h_le_hyp_6664 : (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1) :
    MatrixLinearNs356 * r ^ 2 * (R + Real.sqrt (N * lq) * h_le_hyp_13528) * (2 / 5 * h) ≤ CoreArithmeticNs286 ∧
      (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ MatrixLinearNs356 := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_4982 : 1 ≤ C' := le_trans h_step_hyp_44032 hC'
  have hs : Real.sqrt (N * lq) ≤ Θ ^ 2 := by
    have h1 : N * lq ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hN hlq h_log_lt_hyp_62 (by positivity)
    have h3 : 0 ≤ Θ ^ 3 * (Θ - 2) := mul_nonneg (pow_nonneg h_le_hyp_6660 3) (by linarith)
    have h2 : 2 * Θ ^ 2 * Θ ≤ (Θ ^ 2) ^ 2 := by nlinarith [h3]
    calc Real.sqrt (N * lq) ≤ Real.sqrt ((Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (le_trans h1 h2)
      _ = Θ ^ 2 := Real.sqrt_sq (by positivity)
  have h_step_hyp_61424 : 0 ≤ R + Real.sqrt (N * lq) * h_le_hyp_13528 := add_nonneg h_step_hyp_14068 (mul_nonneg (Real.sqrt_nonneg _) h_ne_zero_hyp_1346)
  have hX : R + Real.sqrt (N * lq) * h_le_hyp_13528 ≤ Θ + Θ ^ 2 * Θ :=
    add_le_add hR (mul_le_mul hs h_norm_hyp_30 h_ne_zero_hyp_1346 (by positivity))
  have norm_le_lem_480 : r ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have core_arithmetic_eq_lem_23628 : r ^ 2 * (R + Real.sqrt (N * lq) * h_le_hyp_13528) ≤ Θ ^ 6 := by
    have h1 : r ^ 2 * (R + Real.sqrt (N * lq) * h_le_hyp_13528) ≤ Θ ^ 2 * (Θ + Θ ^ 2 * Θ) :=
      mul_le_mul norm_le_lem_480 hX h_step_hyp_61424 (by positivity)
    have h5 : 0 ≤ Θ ^ 5 * (Θ - 2) := mul_nonneg (pow_nonneg h_le_hyp_6660 5) (by linarith)
    have h_step_hyp_20874 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [h5, h_step_hyp_20874]
  have hϖ : 0 ≤ 2 / 5 * h := by linarith
  refine ⟨?_, ?_⟩
  · calc MatrixLinearNs356 * r ^ 2 * (R + Real.sqrt (N * lq) * h_le_hyp_13528) * (2 / 5 * h)
          = MatrixLinearNs356 * (r ^ 2 * (R + Real.sqrt (N * lq) * h_le_hyp_13528)) * (2 / 5 * h) := by ring
      _ ≤ C' * Θ ^ 6 * (2 / 5 * h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC' core_arithmetic_eq_lem_23628 (mul_nonneg (by positivity) h_step_hyp_61424) (by linarith)) hϖ
      _ = 2 / 5 * h * C' * Θ ^ 6 := by ring
      _ ≤ CoreArithmeticNs286 := h_le_hyp_8984
  · have hP : 2 / 5 ≤ 2 / 5 * h * C' * Θ ^ 6 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ C' * Θ ^ 6 := by nlinarith
      nlinarith
    have hbase : 1 ≤ C' * Θ ^ 7 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have deriv_coeff_nat_deg_le_lem_6 : C' * Θ ^ 7 ≤ (C' * Θ ^ 7) ^ MatrixLinearNs356 := by
      calc C' * Θ ^ 7 = (C' * Θ ^ 7) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (C' * Θ ^ 7) ^ MatrixLinearNs356 := Real.rpow_le_rpow_of_exponent_le hbase h_step_hyp_44032
    have h_step_hyp_8564 : 2 / 5 * h * (C' * Θ ^ 7) = 2 / 5 * h * C' * Θ ^ 6 * Θ := by ring
    have h_step_hyp_51752 : 2 / 5 * h * C' * Θ ^ 6 * 100 ≤ 2 / 5 * h * C' * Θ ^ 6 * Θ :=
      mul_le_mul_of_nonneg_left hΘ (by linarith)
    calc (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) := by rw [h_step_hyp_8564]; linarith
      _ ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ MatrixLinearNs356 := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hϖ

theorem core_arithmetic_prop_of_sqrt_lem_2 {h W CoreArithmeticNs2910 D X s e L nn m ε ν N₀ C₂ C prod_eq_of_matrix_sum_lem : ℝ} {r : ℕ} (hh : 0 ≤ h) (h_prod_ne_zero_hyp_6 : 0 ≤ W)
    (h_eq_hyp_7034 : CoreArithmeticNs2910 = ((r : ℝ) + 1) / 2 * W) (hW : W ≤ N₀ * nn) (hD : D ≤ h * W * s + h * N₀ * X)
    (hs : s ≤ e + 4 * nn * L) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 1) (hX : 0 ≤ X) (hr : 1 ≤ r) (hrn : (r : ℝ) ≤ nn)
    (hm0 : 0 ≤ m) (hmn : m ≤ nn) (hN₀ : 1 ≤ N₀) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (h_lt_hyp_468 : 0 ≤ ν)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) (hC₂ : 0 ≤ C₂) (hC : C₂ + 3 ≤ C) (htc : prod_eq_of_matrix_sum_lem ≤ h) :
    (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) + prod_eq_of_matrix_sum_lem ≤
      h * CoreArithmeticNs2910 * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnn : 1 ≤ nn := le_trans hr1 hrn
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) = ((r : ℝ) + 1) * r / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hLHS : (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) =
      ((r : ℝ) + 1) / 2 * D + C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 := by
    rw [hch]; field_simp; ring
  rw [hLHS, h_eq_hyp_7034]
  have val_fld_4070 : (0 : ℝ) ≤ N₀ := by linarith
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have h_le_hyp_8874 : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
    have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) prop_fld_734
    have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
    have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
    linarith
  have h_le_hyp_10708 : (ν + 1) ^ 2 ≤ 9 * (nn + 1) * N₀ := by
    have h1 : (ν + 1) ^ 2 ≤ (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_8874 2
    have h2 : (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 = 9 * (m + 1) * N₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have h3 : 9 * (m + 1) * N₀ ≤ 9 * (nn + 1) * N₀ := mul_le_mul_of_nonneg_right (by linarith) val_fld_4070
    linarith
  have h_le_hyp_11036 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hQ : 0 ≤ h * ((r : ℝ) + 1) * N₀ := mul_nonneg (mul_nonneg hh h_le_hyp_11036) val_fld_4070
  have h_nat_deg_hyp_20 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := mul_nonneg hQ (by positivity)
  have h_le_hyp_3318 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * X := mul_nonneg hQ hX
  have hA : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * e) + ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) +
      h * ((r : ℝ) + 1) * N₀ * X / 2 := by
    have h1 : h * W * s ≤ h * W * (e + 4 * nn * L) := mul_le_mul_of_nonneg_left hs (mul_nonneg hh h_prod_ne_zero_hyp_6)
    have h2 : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) = ((r : ℝ) + 1) / 2 * (h * W * e) +
        ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) + h * ((r : ℝ) + 1) * N₀ * X / 2 := by ring
    linarith
  have hB : ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) ≤ 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : W * L ≤ N₀ * nn := le_trans (mul_le_of_le_one_right h_prod_ne_zero_hyp_6 hL) hW
    have h2 : h * ((r : ℝ) + 1) * nn * (W * L) ≤ h * ((r : ℝ) + 1) * nn * (N₀ * nn) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hh h_le_hyp_11036) (by linarith))
    calc ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) = 2 * (h * ((r : ℝ) + 1) * nn * (W * L)) := by ring
      _ ≤ 2 * (h * ((r : ℝ) + 1) * nn * (N₀ * nn)) := by linarith
      _ = 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  have h_le_hyp_2696 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : (r : ℝ) ^ 2 * (ν + 1) ^ 2 ≤ (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) :=
      mul_le_mul_of_nonneg_left h_le_hyp_10708 (by positivity)
    have mvpoly_poly_eq_lem_1986 : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) * nn := by
      calc (r : ℝ) ^ 2 = (r : ℝ) * r := by ring
        _ ≤ ((r : ℝ) + 1) * nn := mul_le_mul (by linarith) hrn (by positivity) h_le_hyp_11036
    have h2 : (r : ℝ) ^ 2 * (nn + 1) ≤ 2 * ((r : ℝ) + 1) * nn ^ 2 := by
      calc (r : ℝ) ^ 2 * (nn + 1) ≤ (((r : ℝ) + 1) * nn) * (nn + 1) := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (by linarith)
        _ ≤ (((r : ℝ) + 1) * nn) * (2 * nn) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h_le_hyp_11036 (by linarith))
        _ = 2 * ((r : ℝ) + 1) * nn ^ 2 := by ring
    have h3 : (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := by
      calc (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) = 9 * N₀ * ((r : ℝ) ^ 2 * (nn + 1)) := by ring
        _ ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) ≤ C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h3) (mul_nonneg hC₂ hh)
    have h5 : 0 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_nonneg hC₂ h_nat_deg_hyp_20
    have core_arithmetic_eq_lem_23628 : C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) = 18 * (C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2)) := by
      ring
    linarith
  have hE : prod_eq_of_matrix_sum_lem ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by
    have h1 : 1 ≤ ((r : ℝ) + 1) * N₀ * nn ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hN₀) (one_le_pow₀ hnn)
    have h2 : h * 1 ≤ h * (((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_le_mul_of_nonneg_left h1 hh
    have h3 : h * (((r : ℝ) + 1) * N₀ * nn ^ 2) = h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by ring
    linarith
  have hK : (C₂ + 3) * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) ≤ C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) :=
    mul_le_mul_of_nonneg_right hC h_nat_deg_hyp_20
  have hKX : (1 / 2 : ℝ) * (h * ((r : ℝ) + 1) * N₀ * X) ≤ C * (h * ((r : ℝ) + 1) * N₀ * X) :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_3318
  have hR : h * (((r : ℝ) + 1) / 2 * W) * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) =
      ((r : ℝ) + 1) / 2 * (h * W * e) + C * (h * ((r : ℝ) + 1) * N₀ * X) +
        C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  rw [hR]
  linarith

theorem sqrt_le_lem_168 {ν ε m N₀ : ℝ} (hm : 0 ≤ m) (hN₀ : 1 ≤ N₀) (prop_fld_734 : ε ≤ 1)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) prop_fld_734
  have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
  have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by
    linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
  linarith

theorem log_exp_le_lem_24 {η : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10000) : Real.exp (((logDef_38 η : ℤ) : ℝ) * η) ≤ 2 := by
  have a1 : ((logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by unfold logDef_38; exact Int.ceil_lt_add_one _
  have a2 : ((logDef_38 η : ℤ) : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right a1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have a3 : Real.log 1.8 + 1 / 10 ≤ Real.log 2 := by
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 1.8)
    rw [Real.log_div (by norm_num) (by norm_num)] at b
    norm_num at b ⊢
    linarith
  calc Real.exp (((logDef_38 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs1924
