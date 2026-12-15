module
public import Proofs.ConvexMeasure.ConvexMeasureNs900CoreArithmeticEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168


theorem convex_measure_prop_lem_874 (artinGaloisDef_1328 : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * artinGaloisDef_1328 + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (h_eq_hyp_7168 : Θ ^ c ≤ T) (prop_fld_1586 : Θ ≤ T) (h_eq_hyp_1070 : T ≤ h)
    (h_le_hyp_14986 : T ^ 30 ≤ h) (h_lt_hyp_1032 : 0 < η) (hη : η ≤ Θ ^ (-c)) (h_le_hyp_1724 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_ne_zero_hyp_608 : 0 ≤ len) (hl : len ≤ N)
    (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20)) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * artinGaloisDef_1328 + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (h_mem_hyp_2866 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ artinGaloisDef_1328 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ artinGaloisDef_1328 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have h_le_hyp_6660 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have h_ne_zero_hyp_1054 : Θ ≠ 0 := h_le_hyp_6660.ne'
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_hyp_7448 : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_le_hyp_398 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le val_fld_2864 h_eq_hyp_1070
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans val_fld_5822 h_eq_hyp_1070
  have prop_fld_2202 : (0 : ℝ) ≤ artinGaloisDef_1328 := Nat.cast_nonneg _
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_52762 : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 hab
  have hA : (Θ ^ 4) ^ artinGaloisDef_1328 = Θ ^ (4 * (artinGaloisDef_1328 : ℝ)) := by
    rw [← pow_mul, h_step_hyp_52762, Nat.cast_mul, Nat.cast_ofNat]
  have h_ne_zero_hyp_1368 : 0 ≤ (Θ ^ 4) ^ artinGaloisDef_1328 := by positivity
  have hP : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 = Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + 10) := by
    rw [hA, h_step_hyp_52762 10, ← Real.rpow_add h_le_hyp_6660]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_le_hyp_6660.le, h_step_hyp_52762 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg h_le_hyp_6660.le _
  have artin_galois_le_of_poly_coeff_lem_2 : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul h_le_hyp_6660.le]
    exact Real.rpow_le_rpow hs hsy hr
  have h_step_hyp_3534 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact artin_galois_le_of_poly_coeff_lem_2 s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * artinGaloisDef_1328 + 20) →
      Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + 10) * s ≤ Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + 10 + y) := (Real.rpow_add h_le_hyp_6660 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have norm_ne_zero_lem_56 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * artinGaloisDef_1328 + c₁ + 10) →
      (Θ ^ 4) ^ artinGaloisDef_1328 * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (artinGaloisDef_1328 : ℝ)) * s ≤ Θ ^ (4 * (artinGaloisDef_1328 : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (4 * (artinGaloisDef_1328 : ℝ) + y) := (Real.rpow_add h_le_hyp_6660 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have h_eq_hyp_8338 := h_step_hyp_3534 ϖ _ h_ne_zero_hyp_1776 hϖ
  have h_lt_hyp_964 := artin_galois_le_of_poly_coeff_lem_2 η (-c) (1 / 4) h_lt_hyp_1032.le hη (by norm_num)
  have hso := h_step_hyp_3534 o _ h_le_hyp_1724 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg h_le_hyp_6660.le c) h_eq_hyp_7168 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul h_le_hyp_6660.le, mul_one_div] at this
    rw [Real.rpow_neg val_fld_2864.le, Real.rpow_neg h_le_hyp_6660.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_le_hyp_6660 _) h1
  have h_le_hyp_5170 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have mvpoly_poly_eq_lem_1986 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_le_hyp_6660.le _) le_rfl (by linarith)
  have polynomial_rings_eq_lem_4406 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) h_eq_hyp_8338 (by linarith only [hc, hc₁, prop_fld_2202])
  have polynomial_rings_eq_lem_3516 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_lt_hyp_1032.le _) h_lt_hyp_964 (by linarith only [hc, hc₁, prop_fld_2202])
  have polynomial_rings_exists_lem_690 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have val_fld_2352 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ h_le_hyp_5170 hTs (by linarith)
  have h_le_hyp_13064 : (Θ ^ 4) ^ artinGaloisDef_1328 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_le_hyp_5170) val_fld_2352
    exact le_mul_of_one_le_right h_ne_zero_hyp_1368 (one_le_pow₀ h_le_hyp_10286)
  have core_arithmetic_le_lem_4402 : (Θ ^ 4) ^ artinGaloisDef_1328 * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * artinGaloisDef_1328 + 10) = (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 := by ring
    have h_ne_zero_hyp_666 : (Θ ^ 4) ^ artinGaloisDef_1328 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h_ne_zero_hyp_1054)
    calc (Θ ^ 4) ^ artinGaloisDef_1328 * t ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * (2 * h / Θ ^ (4 * artinGaloisDef_1328 + 10)) :=
          mul_le_mul_of_nonneg_left ht h_ne_zero_hyp_1368
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 3 * Θ ^ 30 = Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 3 * Θ ^ 30 = Θ ^ (12 * artinGaloisDef_1328 + 30) by ring, h_step_hyp_52762]; norm_num
  have h_step_hyp_42156 : Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add h_le_hyp_6660]
    calc Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30 + -(c / 10)) := (Real.rpow_add h_le_hyp_6660 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have val_fld_2500 : (Θ ^ 4) ^ artinGaloisDef_1328 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) infPlaceFinPlaceDiscrDef.le) hu0
    have key : ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ artinGaloisDef_1328) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) h_ne_zero_hyp_1776
        _ = 4 * h ^ 2 * (Θ ^ (12 * (artinGaloisDef_1328 : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left h_step_hyp_42156 (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ artinGaloisDef_1328 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ artinGaloisDef_1328) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_ne_zero_hyp_1368]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ artinGaloisDef_1328 * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ artinGaloisDef_1328 * B = h / 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ artinGaloisDef_1328 * t +
        (Θ ^ 4) ^ artinGaloisDef_1328 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ artinGaloisDef_1328 * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 infPlaceFinPlaceDiscrDef.le
    have t2 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 infPlaceFinPlaceDiscrDef.le
    have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 infPlaceFinPlaceDiscrDef.le
    have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 infPlaceFinPlaceDiscrDef.le
    have matrix_linear_eq_lem_1684 := mul_le_mul_of_nonneg_left val_fld_2352 infPlaceFinPlaceDiscrDef.le
    have t8 := mul_le_mul_of_nonneg_left h_le_hyp_13064 infPlaceFinPlaceDiscrDef.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg infPlaceFinPlaceDiscrDef.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * matrix_linear_le_lem_2088 + 2 * matrix_linear_lt_lem_352 + core_arithmetic_le_lem_4402 + val_fld_2500 + 2 * matrix_linear_eq_lem_1684 + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt infPlaceFinPlaceDiscrDef.le
  have h_ne_zero_hyp_1144 : 0 < Real.sqrt h := Real.sqrt_pos.mpr infPlaceFinPlaceDiscrDef
  have h_step_hyp_36492 : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt infPlaceFinPlaceDiscrDef.le
    have := Real.log_le_sub_one_of_pos h_ne_zero_hyp_1144
    linarith
  have h_log_le_hyp_386 : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos infPlaceFinPlaceDiscrDef val_fld_2864) (mul_le_mul_of_nonneg_left h_eq_hyp_1070 infPlaceFinPlaceDiscrDef.le)
    rw [Real.log_mul infPlaceFinPlaceDiscrDef.ne' infPlaceFinPlaceDiscrDef.ne'] at h1
    push_cast
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822))
  have h_le_hyp_4852 : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg val_fld_2864.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact h_le_hyp_14986)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [h_mem_hyp_2866, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos h_le_hyp_6660 2)) (by norm_num))]
    have h_le_hyp_2356 : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h_le_hyp_6660.le prop_fld_1586 2
    have h_step_hyp_14216 : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_log_le_hyp_386 h_step_hyp_14216) (by linarith only [h_le_hyp_2356]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_398 (pow_nonneg val_fld_2864.le _)) h_ne_zero_hyp_1144.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right h_le_hyp_4852 h_ne_zero_hyp_1144.le
      _ = h := hsq
  have h_step_hyp_61424 : 0 ≤ X := by rw [h_mem_hyp_2866]; exact mul_nonneg (by positivity) h_log_le_hyp_998
  have core_arithmetic_eq_lem_15176 : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos h_le_hyp_6660 2))
    have h_dvd_hyp_98 : Θ ≤ Θ ^ 8 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [h_le_hyp_7448, h_dvd_hyp_98]) (by positivity)
      _ = Θ ^ 10 := by ring
  have h_prod_ne_zero_hyp_6 : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have h_le_hyp_14790 : (Θ ^ 4) ^ artinGaloisDef_1328 * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 infPlaceFinPlaceDiscrDef.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) infPlaceFinPlaceDiscrDef.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg h_le_hyp_6660.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg h_lt_hyp_1032.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have h_le_hyp_6438 : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 infPlaceFinPlaceDiscrDef.le
    have witt_subspace_eq_lem_2272 : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg h_le_hyp_6438 h_le_hyp_5170
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) matrix_linear_exists_lem_1318) s2) witt_subspace_eq_lem_2272
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ artinGaloisDef_1328 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg prop_fld_1538 h_ne_zero_hyp_1368) hB0) (mul_nonneg (by positivity) h_log_le_hyp_998)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg h_le_hyp_6660.le _
  have g1 := norm_ne_zero_lem_56 _ _ (Real.sqrt_nonneg _) h_eq_hyp_8338 (by linarith)
  have g2 := norm_ne_zero_lem_56 _ _ (Real.rpow_nonneg h_lt_hyp_1032.le _) h_lt_hyp_964 (by linarith)
  have coreArithmeticDef_2204 := norm_ne_zero_lem_56 _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, prop_fld_2202])
  have artin_galois_eq_lem_10278 : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, prop_fld_2202]))
  have h_le_hyp_7092 : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [h_step_hyp_52762 10, ← Real.rpow_add h_le_hyp_6660]; congr 1; push_cast; ring
  have h_le_hyp_4976 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [h_le_hyp_7448]) (le_self_pow₀ h_le_hyp_10286 (by norm_num))) h_le_hyp_6660.le
      _ = Θ ^ 10 := by ring
  have h_step_hyp_42892 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_hyp_4976 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 h_le_hyp_10286
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ artinGaloisDef_1328 * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left h_le_hyp_14790 prop_fld_1538) (mul_nonneg prop_fld_1538 (mul_nonneg h_ne_zero_hyp_1368 hB0)) (mul_nonneg (by norm_num) h_le_hyp_6660.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, h_le_hyp_7448]) hX h_step_hyp_61424 (mul_nonneg (by norm_num) h_le_hyp_6660.le)
    have matrix_linear_le_lem_2088 : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg h_le_hyp_6660.le h_prod_ne_zero_hyp_6)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ artinGaloisDef_1328 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ artinGaloisDef_1328 * B)) + (200 * N + len + 2) * X := by
      rw [h_mem_hyp_2866]; ring
    rw [e]
    have matrix_linear_lt_lem_352 := mul_nonneg h_le_hyp_6660.le h_prod_ne_zero_hyp_6
    linarith only [t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]
  · rw [h_le_hyp_7092]
    have hI0 : 0 ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg h_ne_zero_hyp_1368 (by positivity)) (by linarith only [h_le_hyp_1724])
    have hI : (Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ artinGaloisDef_1328 * Real.sqrt ϖ + (Θ ^ 4) ^ artinGaloisDef_1328 * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ artinGaloisDef_1328 * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) artin_galois_eq_lem_10278 h_le_hyp_1724 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, h_step_hyp_42892]
  · rw [h_le_hyp_7092]; linarith only [artin_galois_eq_lem_10278, hw1, h_step_hyp_42892, hw0]

theorem card_le_lem_514 (artinGaloisDef_1328 : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (artinGaloisDef_1328 + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * artinGaloisDef_1328 + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (artinGaloisDef_1328 + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have h_le_hyp_1580 : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by positivity) F.artin_galois_le_lem_1846
  have h_le_hyp_1724 : 0 ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864 _
  have h_eq_hyp_7168 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.prop_fld_538 c le_rfl
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using F.prop_fld_538 1 (by omega)
  have h_eq_hyp_1070 : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold IsLogSqrtExistsPred2 convexMeasureDef_182
  exact convex_measure_prop_lem_874 artinGaloisDef_1328 (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (o₁ sc) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) hc₁ hcR F.core_arithmetic_le_lem_686 F.artin_galois_le_lem_1846
    h_eq_hyp_7168 prop_fld_1586 h_eq_hyp_1070 (F.T_pow 30 h_le_hyp_1580) F.val_fld_6058 F.prop_fld_1322 h_le_hyp_1724 F.prop_fld_2200 F.prop_fld_726 (Nat.cast_nonneg _) F.exp_le_lem_612
    (Nat.cast_nonneg _) F.witt_subspace_le_lem_564 (Nat.cast_nonneg _) F.mvpoly_poly_le_lem_180 F.prop_fld_518 F.val_fld_2032 (NNReal.coe_nonneg _)
    F.matrix_linear_le_lem_810 _ rfl _ rfl

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
