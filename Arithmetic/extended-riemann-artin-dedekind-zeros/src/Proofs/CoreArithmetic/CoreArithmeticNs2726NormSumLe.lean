module
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs2726

open AnalyticZeroFree

theorem norm_sum_le_of_card_lem_4 {A C₀ polynomialRingsDef_178 C c m κ : ℕ} (hC : C = 2 * (A + C₀ + polynomialRingsDef_178 + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : CoreArithmeticNs3364} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (prop_fld_1586 : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((polynomialRingsDef_178 : ℝ) * (m : ℝ) ^ 3 * √ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 7) *
        √(Fintype.card (ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m) : ℝ) + 2 * ConvexMeasureNs1482.tendstoDef sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_61424 : (0 : ℝ) < Θ ^ A := pow_pos h_le_hyp_6660 _
  have h_le_hyp_11368 : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ h_le_hyp_10286
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos h_le_hyp_6660 _) prop_fld_1586
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) prop_fld_1586
  have log_height_abs_le_lem : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ h_le_hyp_10286
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ polynomialRingsDef_178 * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul h_le_hyp_6660.le]
    rw [show (-(((2 * (A + C₀ + polynomialRingsDef_178 + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + polynomialRingsDef_178 + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have h_sum_hyp_8 : ∀ j ≤ 7, ConvexMeasureNs1482.tendstoDef sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold ConvexMeasureNs1482.tendstoDef
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have val_fld_5594 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have h_dvd_hyp_30 : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_le_hyp_6660 _) prop_fld_1586 (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
          congr 1
          ring
  have h_step_hyp_4904 : ∀ j, 0 ≤ ConvexMeasureNs1482.tendstoDef sc j := fun j => Real.rpow_nonneg val_fld_2864.le _
  have hcard : (Fintype.card (ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have h_step_hyp_14068 : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_le_hyp_6660.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with h_step_hyp_26958
  set R := √((m : ℝ) + 1) with h_eq_hyp_7114
  set matrix_linear_eq_lem_8308 := ConvexMeasureNs1482.tendstoDef sc 5
  set core_arithmetic_eq_lem_18972 := ConvexMeasureNs1482.tendstoDef sc 6
  set h_eq_hyp_5750 := ConvexMeasureNs1482.tendstoDef sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with h_step_hyp_46612
  have h_le_hyp_5278 : matrix_linear_eq_lem_8308 ≤ E := h_sum_hyp_8 5 (by norm_num)
  have h_exp_le_hyp_48 : core_arithmetic_eq_lem_18972 ≤ E := h_sum_hyp_8 6 (by norm_num)
  have h_eq_hyp_7116 : h_eq_hyp_5750 ≤ E := h_sum_hyp_8 7 (by norm_num)
  have he : matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750 ≤ 3 * E := by linarith
  have h_exp_le_hyp_26 : 0 ≤ core_arithmetic_eq_lem_18972 := h_step_hyp_4904 6
  have h_ne_zero_hyp_1642 : 0 ≤ E := by positivity
  have h_step_hyp_41748 : (C₀ : ℝ) * polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ polynomialRingsDef_178 * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := log_height_abs_le_lem C₀
    have := log_height_abs_le_lem polynomialRingsDef_178
    gcongr
  have h_step_hyp_46546 : Θ ^ C₀ * Θ ^ polynomialRingsDef_178 * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have h_lt_hyp_1900 : (C₀ : ℝ) * (matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := log_height_abs_le_lem C₀
    have h5 : 0 ≤ matrix_linear_eq_lem_8308 := h_step_hyp_4904 5
    have h7 : 0 ≤ h_eq_hyp_5750 := h_step_hyp_4904 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR h_step_hyp_14068 hb
  have hsum : (C₀ : ℝ) * (polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε + matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * R + 2 * core_arithmetic_eq_lem_18972 ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε + matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * R =
        (C₀ : ℝ) * polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * R := by ring
    have h_step_hyp_48100 : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
      have core_arithmetic_eq_lem_23628 : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
      have prop_fld_20 : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have h_mem_hyp_2608 : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [h_step_hyp_46612]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_48100 h_mem_hyp_2608.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have h_eq_hyp_322 : (C₀ : ℝ) * (polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε + matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * (K * R) + 2 * core_arithmetic_eq_lem_18972 ≤
      ((C₀ : ℝ) * (polynomialRingsDef_178 * (m : ℝ) ^ 3 * √ε + matrix_linear_eq_lem_8308 + matrix_linear_eq_lem_8308 + h_eq_hyp_5750) * R + 2 * core_arithmetic_eq_lem_18972) * K := by
    nlinarith [mul_nonneg h_exp_le_hyp_26 (sub_nonneg.2 hK1)]
  calc _ ≤ _ := h_eq_hyp_322
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs2726

end
