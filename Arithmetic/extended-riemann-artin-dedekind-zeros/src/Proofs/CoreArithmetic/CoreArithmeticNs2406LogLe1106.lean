module
public import Proofs.ConvexMeasure.CutOutInWeightSqrtExistsPred2
public import Proofs.ConvexMeasure.ConvexMeasureNs958ConvexMeasureZmod

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs2406

open AnalyticZeroFree ArtinDedekindLSeries.CutOutInWeight

theorem log_le_lem_1106 {ConvexMeasureNs1494 D C h W ρ E T Θ : ℝ} {K : ℕ} (h_sum_le_hyp_132 : 0 ≤ ConvexMeasureNs1494) (h_prod_eq_hyp_8 : ConvexMeasureNs1494 ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (val_fld_5594 : 0 ≤ C) (hC : C ≤ Θ ^ K) (h_prod_ne_zero_hyp_6 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (h_lt_hyp_894 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (h_step_hyp_4904 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (diff_on_diff_exists_lem_8 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    ConvexMeasureNs1494 * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ h_le_hyp_10286
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ h_le_hyp_10286) hTK
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : ConvexMeasureNs1494 * D ≤ H := by
    calc ConvexMeasureNs1494 * D ≤ Θ * (h * Θ) := mul_le_mul h_prod_eq_hyp_8 hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) infPlaceFinPlaceDiscrDef
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC infPlaceFinPlaceDiscrDef) hW h_prod_ne_zero_hyp_6 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ h_lt_hyp_894 (by positivity)
    have matrix_linear_eq_lem_9940 : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := matrix_linear_eq_lem_9940
      _ = 4 * H := by rw [hH]; ring
  have h_le_hyp_12366 : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have h_norm_lt_hyp_22 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have mvpoly_poly_eq_lem_1986 : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left h_le_hyp_12366 infPlaceFinPlaceDiscrDef
    have polynomial_rings_eq_lem_4406 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) infPlaceFinPlaceDiscrDef
    have h_ne_zero_hyp_280 : 0 ≤ H := by positivity
    nlinarith
  have val_fld_1694 : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have prop_fld_1586 : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) h_le_hyp_12366
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have matrix_linear_eq_lem_12938 : T ≤ T ^ 4 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith
  have h_ne_zero_hyp_2010 : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left prop_fld_1586 (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have h_ne_zero_hyp_280 : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem log_le_lem_538 {ConvexMeasureNs1494 ArtinGaloisNs1956 D C h W ρ E T Θ : ℝ} (h_prod_eq_hyp_8 : ConvexMeasureNs1494 ≤ ArtinGaloisNs1956) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (h_step_hyp_4904 : 0 ≤ E) (hΘ : 100 ≤ Θ) (h_exp_le_hyp_2 : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (diff_on_diff_exists_lem_8 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    ConvexMeasureNs1494 * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      ArtinGaloisNs1956 * D + (C + 1) * h * W * ρ * (E + 1) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by nlinarith) h_exp_le_hyp_2
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans (by positivity) hh
  have a1 : ConvexMeasureNs1494 * D ≤ ArtinGaloisNs1956 * D := mul_le_mul_of_nonneg_right h_prod_eq_hyp_8 hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have mvpoly_poly_eq_lem_1986 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
    have polynomial_rings_eq_lem_4406 : 6 * Θ ≤ T ^ 2 := by nlinarith
    have polynomial_rings_eq_lem_3516 : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem core_arithmetic_le_lem_1834 {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr val_fld_2864.le)

theorem core_arithmetic_le_lem_6528 {witt_fld o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    witt_fld * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ witt_fld * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := core_arithmetic_le_lem_1834 hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_3318 {U Θ h_le_hyp_13528 : ℝ} (hl : h_le_hyp_13528 ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * h_le_hyp_13528 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sqrt_le_lem_34 {G M CoreArithmeticNs1070 δ a c e b : ℝ} (hM : 1 ≤ M) (h_ne_zero_hyp_1506 : 0 ≤ G) (hG : G ≤ M * CoreArithmeticNs1070 ^ 2) (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * CoreArithmeticNs1070 ≤
      M * (CoreArithmeticNs1070 * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_40234 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have h_sqrt_hyp_16 : Real.sqrt M ^ 2 = M := Real.sq_sqrt prop_fld_1538
  have hsG : Real.sqrt G ≤ Real.sqrt M * CoreArithmeticNs1070 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ CoreArithmeticNs1070), ← Real.sqrt_mul prop_fld_1538]; exact Real.sqrt_le_sqrt hG
  have h_le_hyp_13058 : Real.sqrt G ^ 2 = G := Real.sq_sqrt h_ne_zero_hyp_1506
  have h_sqrt_eq_hyp_8 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination h_le_hyp_13058
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * CoreArithmeticNs1070 * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * CoreArithmeticNs1070) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * CoreArithmeticNs1070 * s := by ring
      _ = 2 * M * CoreArithmeticNs1070 * s := by rw [h_sqrt_hyp_16]
  have matrix_linear_eq_lem_9940 : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * CoreArithmeticNs1070 * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [h_sqrt_hyp_16]; gcongr
      _ ≤ 10 * M * CoreArithmeticNs1070 * s := by nlinarith [mul_nonneg (mul_nonneg prop_fld_1538 hs0) (sub_nonneg.mpr h_le_hyp_4398)]
  rw [e1]
  nlinarith

theorem core_arithmetic_le_lem_1436 {M T S s0 : ℝ} (hT : 1 ≤ T) (prop_fld_1538 : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : artinGaloisDef_72 (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have val_fld_2864 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ val_fld_2864 (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow val_fld_2864.le, Real.rpow_neg val_fld_2864.le]
  unfold artinGaloisDef_72
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem tensor_liouville_le_lem_172 {sc : CoreArithmeticNs3364} {η P : ℝ} (hT : 1 ≤ sc.T) (h_lt_hyp_1032 : 0 < η) (h_le_hyp_6070 : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η) :
    ConvexMeasureNs1482.tendstoDef sc 4 ≤ Real.sqrt η / 200 ∧ ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_exp_hyp_112 : ConvexMeasureNs1482.tendstoDef sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt h_lt_hyp_1032.le
  have h_step_hyp_56530 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact h_le_hyp_6070
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have complex_analytic_lt_lem_12 : sc.T ^ (-(3 / 4 : ℝ)) ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := ConvexMeasureNs958.matrix_linear_le_lem_866 hT (by norm_num)
  have h3 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 9 := ConvexMeasureNs958.matrix_linear_le_lem_866 hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem abelian_heights_le_lem_966 {CoreArithmeticNs1070 n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (h_ideal_norm_ideal_ne_zero_hyp : 0 ≤ CoreArithmeticNs1070) (h_le_hyp_4398 : CoreArithmeticNs1070 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    CoreArithmeticNs1070 * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have core_arithmetic_prop_lem_2620 : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have h_eq_zero_hyp_18 : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ CoreArithmeticNs1070 * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_ideal_norm_ideal_ne_zero_hyp
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right h_le_hyp_4398 h_eq_zero_hyp_18
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs2406

end
