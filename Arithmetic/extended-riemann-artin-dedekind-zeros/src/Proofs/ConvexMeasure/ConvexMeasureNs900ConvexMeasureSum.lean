module
public import Proofs.ConvexMeasure.ConvexMeasureNs900ConvexMeasure874
public import Proofs.ConvexMeasure.ConvexMeasureNs900ExpSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_sum_lem_2 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) * convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) ≤ 2 ^ G) ∧
    (logCardSumDef_2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      wittSubspaceDef_860 η m f m) + L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ)
      (Θ ^ (-c₁) / 4) (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + (70 + artinGaloisDef_1328) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (matrixDef_284 + 30) * Real.log sc.T) + (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ logCardSumDef_2 h η m f e E) ∧
    (0 ≤ IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + (70 + artinGaloisDef_1328) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (matrixDef_284 + 30) * Real.log sc.T) ∧
    (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have h_step_hyp_39136 : 10 ^ 6 * (artinGaloisDef_1328 + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have h_le_hyp_4558 : (10 : ℝ) ^ 9 ≤ Θ := F.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4558
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_14124 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.artin_galois_le_lem_1846
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_norm_hyp_30 : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR h_log_le_hyp_614) F.val_fld_426
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := F.prop_fld_538 2 (by omega)
  have h_le_hyp_5096 : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_4558 h_le_hyp_6660.le
    linarith
  have prop_fld_1586 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have val_fld_5644 : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have h_le_hyp_9366 : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 2) val_fld_2864.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have val_fld_4070 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.witt_subspace_le_lem_564.trans F.exp_le_lem_612
  have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_29554 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.prop_fld_500, F.prop_fld_726, mul_le_mul_of_nonneg_left h_le_hyp_10286 prop_fld_1538]
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := by
    have := F.finrank_le_lem_122
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h_le_hyp_8540 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ h_le_hyp_6660.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 h_le_hyp_6660.le)
    linarith
  have h_le_hyp_6070 : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.prop_fld_1322]
  obtain ⟨h_scheme_hyp_4, hD0, hD', hw0, h_val_hyp_170⟩ :=
    log_sum_le_lem_54 infPlaceFinPlaceDiscrDef F.val_fld_6058 h_le_hyp_6070 H.coreArithmeticDef_804 H.val_le_lem_24 H.tot_deg_le_lem_36 F.prop_fld_2266 H.prop_fld_590 H.submodule_le_lem_128 h_le_hyp_10286 h_le_hyp_6188
  obtain ⟨hK0, h_le_hyp_6564, h_mem_hyp_370, -⟩ := card_le_lem_514 artinGaloisDef_1328 c₁ hc₁ c h_step_hyp_39136 F
  have h_step_hyp_61424 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5822)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_lt_hyp_1256 : wittSubspaceDef_860 η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := h_val_hyp_170 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have h_weighted_homog_hyp_4 : h * Real.log 2 * wittSubspaceDef_860 η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) infPlaceFinPlaceDiscrDef
  have log_height_le_lem_26 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg infPlaceFinPlaceDiscrDef prop_fld_1538) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul h_step_hyp_29554 h_le_hyp_2356 (by positivity) val_fld_2864.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 infPlaceFinPlaceDiscrDef
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef (pow_nonneg val_fld_2864.le 3))
        (by have := mul_le_mul hh hh (by norm_num) infPlaceFinPlaceDiscrDef; linarith)
    linarith
  have h_step_hyp_62794 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg infPlaceFinPlaceDiscrDef prop_fld_1538) (one_le_pow₀ h_le_hyp_10286)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.prop_fld_726])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul prop_fld_1538]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq h_le_hyp_6660.le
  have h_log_le_hyp_690 : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have h_ne_zero_hyp_1368 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [h_log_le_hyp_690]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [h_log_le_hyp_690]; linarith)
      (by rw [h_log_le_hyp_690]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) h_le_hyp_6660.le))
  have h_mem_hyp_2742 := mul_le_mul F.exp_le_lem_612 hA h_ne_zero_hyp_1368 (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 val_fld_2864.le
  have h_step_hyp_20156 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have h_step_hyp_968 : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, h_step_hyp_20156, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have h_le_hyp_6614 : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_14124 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_6614 hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have h_step_hyp_50390 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right prop_fld_1586 (sq_nonneg sc.T⁻¹)]
  have h_le_hyp_2938 : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have h_le_hyp_13608 : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have h_le_hyp_11280 : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_11280 (mul_nonneg h_le_hyp_6660.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have h_le_hyp_1842 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right h_le_hyp_6660.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.tot_deg_le_fld (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * artinGaloisDef_1328 + 10) := div_pos (by linarith) (pow_pos h_le_hyp_6660 _)
  have h_le_hyp_10858 : 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 30 * Θ ^ (4 * artinGaloisDef_1328 + 10) / h := by
    calc 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * artinGaloisDef_1328 + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.prop_fld_270
      _ = 30 * Θ ^ (4 * artinGaloisDef_1328 + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * artinGaloisDef_1328 + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have h_lt_hyp_556 : Θ ^ (4 * artinGaloisDef_1328 + 11) ≤ sc.T := F.prop_fld_538 _ (by omega)
    calc Θ ^ (4 * artinGaloisDef_1328 + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right h_lt_hyp_556 infPlaceFinPlaceDiscrDef
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left val_fld_2864.le (pow_pos val_fld_2864 3) val_fld_5644
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have h_le_hyp_14390 : Θ * (30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left h_le_hyp_10858 h_le_hyp_6660.le
    have a2 : Θ * (30 * Θ ^ (4 * artinGaloisDef_1328 + 10) / h) = 30 * (Θ ^ (4 * artinGaloisDef_1328 + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.exp_le_lem_612 (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) by positivity)
  have h_step_hyp_52242 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add h_le_hyp_6660]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg h_le_hyp_6660.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.card_le_lem_534
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h_le_hyp_10286)) (one_le_pow₀ h_le_hyp_10286)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := le_trans hX1 F.artin_galois_le_lem_1336
  have h_mem_hyp_2636 : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 * Θ = Θ ^ (4 * artinGaloisDef_1328 + 21) := by ring
    have h1 : Θ ^ (4 * artinGaloisDef_1328 + 21) ≤ sc.T := F.prop_fld_538 _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20)
    linarith [F.mvpoly_poly_le_lem_180]
  have h_step_hyp_3990 : 0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := Real.log_nonneg schemes_curves_mem_lem_272
  have h_log_hyp_464 : Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) h_mem_hyp_2636
  have hAU : (L.sum : ℝ) * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.exp_le_lem_612 (show 0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left h_log_hyp_464 h_le_hyp_6660.le
    have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left h_norm_hyp_30 h_le_hyp_6660.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.prop_fld_538 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg h_le_hyp_6660.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul h_le_hyp_6660.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have h_le_hyp_2288 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_3432 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg h_le_hyp_6660.le 4)]
  have h_le_hyp_7886 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_14582 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ 4 by norm_num)
  have h_le_hyp_8036 : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have h_le_hyp_14706 : 6 * Θ ≤ Θ ^ 2 := by linarith
  have h_le_hyp_13326 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_hyp_6660.le 3
  have hU := H.combinatorics_graph_le_lem_2790
  have h_le_hyp_3554 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have h_le_hyp_13338 : ((70 : ℝ) + artinGaloisDef_1328) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + artinGaloisDef_1328 ≤ c by omega)) h_log_le_hyp_614) F.val_fld_426
  have h_log_le_hyp_4 : ((matrixDef_284 : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show matrixDef_284 + 30 ≤ c by omega)) h_log_le_hyp_614) F.val_fld_426
  have h_le_hyp_14602 : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) h_log_le_hyp_614) F.val_fld_426
  have hlo := H.lo_le
  have h_le_hyp_15048 : 0 ≤ lo := le_trans H.prop_fld_996 H.core_arithmetic_le_lem_2532
  have h_le_hyp_1724 : 0 ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _
  have hG : 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) * convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) ≤ 2 ^ G := by
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := by linarith
    calc 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) * convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) ≤ 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) * (2 ^ G / (2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold convexMeasureDef_456; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, h_step_hyp_61424, h_ne_zero_hyp_1368, hy0, by positivity, by positivity, ?_, h_le_hyp_1724,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg h_le_hyp_6660.le 4) artinGaloisDef_1328)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.val_fld_6058.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) h_le_hyp_1724)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + artinGaloisDef_1328 by positivity) h_log_le_hyp_614
    have := pow_nonneg h_le_hyp_6660.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ matrixDef_284 + 30 by positivity) h_log_le_hyp_614
    linarith
  · linarith [mul_nonneg infPlaceFinPlaceDiscrDef prop_fld_1538]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.prop_fld_2266 s hs
      have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
