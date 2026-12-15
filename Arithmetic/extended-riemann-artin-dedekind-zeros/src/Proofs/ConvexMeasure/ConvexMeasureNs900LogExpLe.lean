module
public import Proofs.ConvexMeasure.ConvexMeasureNs900CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem log_exp_le_lem_24 {η : ℝ} (hη : 0 < η) (h_step_hyp_56530 : η ≤ 100⁻¹) : Real.exp (logDef_38 η * η) ≤ 1.9 := by
  have h1 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold logDef_38
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (logDef_38 η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (logDef_38 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left h_step_hyp_56530 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem convex_measure_prop_lem_1448 {ω : ConvexMeasureNs10} {h T : ℝ} (h_step_hyp_26740 : 1 ≤ h) (h_le_hyp_1528 : 10 ^ 9 ≤ T) (h_le_hyp_4852 : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : PolynomialRingsNs52.ConvexMeasureStruct30 ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_mem_hyp_2814 : T ≤ h * T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_5502 : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_le_hyp_4852 val_fld_2864.le
  have h_le_hyp_13450 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ h_le_hyp_4734 (by norm_num)
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_13264 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  exact
    { prop_fld_1016 := by linarith
      prop_fld_2148 := by  linarith
      prop_fld_396 := by  linarith
      prop_fld_560 := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      prop_fld_1112 := by rw [one_div]
      prop_fld_2226 := inv_le_one_of_one_le₀ (by linarith)
      coeff_nat_deg_sum_iff_lem := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem convex_measure_le_lem_1284 {Θ k ϖ : ℝ} {artinGaloisDef_1328 c : ℕ} (hΘ : 2 ≤ Θ) (core_arithmetic_exists_lem_758 : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20)) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * artinGaloisDef_1328 + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ artinGaloisDef_1328 * ϖ ≤ 1 := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ artinGaloisDef_1328 ≤ Θ ^ (8 * artinGaloisDef_1328 + 21) := by
    calc k * (Θ ^ 4) ^ artinGaloisDef_1328 ≤ 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20) * (Θ ^ 4) ^ artinGaloisDef_1328 := by gcongr
      _ = 2 * Θ ^ (8 * artinGaloisDef_1328 + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * artinGaloisDef_1328 + 20) := by gcongr
      _ = Θ ^ (8 * artinGaloisDef_1328 + 21) := by ring
  have hB : Θ ^ (8 * artinGaloisDef_1328 + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h_le_hyp_6660]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * artinGaloisDef_1328 + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ artinGaloisDef_1328 * ϖ ≤ Θ ^ (8 * artinGaloisDef_1328 + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ h_ne_zero_hyp_1776 (by positivity)
    _ ≤ 1 := hB

theorem log_le_lem_1270 {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (h_le_hyp_14978 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_log_le_hyp_806 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos h_le_hyp_6660; linarith
  have h_log_le_hyp_556 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have h_le_hyp_2356 : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) h_le_hyp_14978
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK h_log_le_hyp_806 h_log_le_hyp_556 (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2356 (sq_nonneg Θ)]

theorem convex_measure_prop_lem_544 {artinGaloisDef_1328 c : ℕ} {Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} (h_le_hyp_10286 : 1 ≤ Θ) (hc : 4 * artinGaloisDef_1328 ≤ c)
    (hE : ConvexMeasureNs1330 c Θ sc h η M) : ConvexMeasureNs1330 artinGaloisDef_1328 (Θ ^ 4) sc h η M := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_7448 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have CoreArithmeticNs3744 := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1330.mono (show artinGaloisDef_1328 ≤ c by omega) hE
  have CoreArithmeticNs2568 := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1330.mono hc hE
  exact { CoreArithmeticNs3744 with
    prop_fld_1010 := by rw [← pow_mul]; exact CoreArithmeticNs2568.prop_fld_1010
    prop_fld_1322 := by
      have h := CoreArithmeticNs2568.prop_fld_1322
      have hh : (Θ ^ 4) ^ (-(artinGaloisDef_1328 : ℝ)) = Θ ^ (-((4 * artinGaloisDef_1328 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul h_le_hyp_6660.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    log_le_lem_1572 := CoreArithmeticNs3744.log_le_lem_1572.trans h_le_hyp_7448
    log_le_fld_64 := CoreArithmeticNs3744.log_le_fld_64.trans h_le_hyp_7448
    log_le_fld_74 := CoreArithmeticNs3744.log_le_fld_74.trans h_le_hyp_7448 }

theorem convex_measure_prop_of_card_lem (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    ConvexMeasureStruct100 artinGaloisDef_1328 (Θ ^ 4) w sc h η m f (convexMeasureDef_216 Θ) (convexMeasureDef_768 (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))
    (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (convexMeasureDef_182 h Θ) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := by have := F.core_arithmetic_le_lem_686; norm_num at this; linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using F.prop_fld_538 1 (by omega)
  have h_le_hyp_7448 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_2042 : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by norm_num))
  have h_le_hyp_4336 : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [h_le_hyp_2042, h_le_hyp_6660]
  have h_le_hyp_3220 : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_50 : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h_le_hyp_8246 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.val_fld_426, mul_le_mul_of_nonneg_left h_log_le_hyp_50 (Nat.cast_nonneg (α := ℝ) c)]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_hyp_11988 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_le_hyp_4388]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.prop_fld_726
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_step_hyp_29554 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.prop_fld_500, h_step_hyp_58010]
  have prop_fld_1940 : (3 : ℝ) ≤ (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ artinGaloisDef_1328 := one_le_pow₀ (one_le_pow₀ h_le_hyp_10286)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    have h3 := mul_le_mul h1 h2 h_le_hyp_6660.le (by positivity)
    linarith only [h3, F.artin_galois_le_lem_1336, h_le_hyp_4388]
  have h_step_hyp_40026 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 = Θ ^ (4 * artinGaloisDef_1328 + 20) := by rw [← pow_mul, ← pow_add]
  have core_arithmetic_eq_lem_1694 : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ 2 * Θ ^ (4 * artinGaloisDef_1328 + 20) := h_step_hyp_40026 ▸ F.mvpoly_poly_le_lem_180
  have h_le_hyp_14978 : 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ Θ ^ (4 * artinGaloisDef_1328 + 21) := by
    calc 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ 4 * Θ ^ (4 * artinGaloisDef_1328 + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * artinGaloisDef_1328 + 20) := by gcongr; linarith
      _ = Θ ^ (4 * artinGaloisDef_1328 + 21) := by ring
  have h_mem_hyp_2636 : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * artinGaloisDef_1328 + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * artinGaloisDef_1328 + 21) = Θ ^ (((1000 * (4 * artinGaloisDef_1328 + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * artinGaloisDef_1328 + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul h_le_hyp_6660.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.prop_fld_538 _ (by omega)) (by norm_num)
    linarith
  have h_step_hyp_16312 : sc.T ^ artinGaloisDef_1328 ≤ (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) := by
    calc sc.T ^ artinGaloisDef_1328 = sc.T ^ (artinGaloisDef_1328 + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * artinGaloisDef_1328 + 10) :=
          div_le_div₀ infPlaceFinPlaceDiscrDef.le (F.T_pow _ (by omega))      (by positivity) (F.prop_fld_538 _ (by omega))
      _ ≤ _ := F.prop_fld_270
  have hθ : (convexMeasureDef_216 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [convexMeasureDef_216, Real.coe_toNNReal _ (by positivity), Real.rpow_neg h_le_hyp_6660.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have val_fld_6672 : (4 : ℝ) ≤ convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.combinatorics_graph_le_lem_480]
  have h_step_hyp_56530 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.prop_fld_1322.trans (h1.trans (inv_anti₀ (by norm_num) h_le_hyp_4388))
  have h_step_hyp_40234 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have val_fld_6406 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_14146 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_step_hyp_40234 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.prop_fld_538 3 (by omega)) h_step_hyp_29554 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_le_hyp_11138 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_step_hyp_11988 (by positivity)).trans F.prop_fld_500
  have h_le_hyp_1410 := H.log_le_fld_48 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_le_hyp_1410
  have hcc : (artinGaloisDef_1328 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : artinGaloisDef_1328 + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact convex_measure_prop_lem_544 h_le_hyp_10286 (by omega) H.env
    prop_fld_270 := h_step_hyp_16312
    abelian_heights_eq_lem_2442 := H.abelian_heights_eq_lem_2442
    coreArithmeticDef_804 := H.coreArithmeticDef_804
    val_le_lem_24 := H.val_le_lem_24
    ratio := log_exp_le_lem_24 F.val_fld_6058 h_step_hyp_56530
    prop_fld_2084 := by
      have h_step_hyp_39132 : h ≠ 0 := infPlaceFinPlaceDiscrDef.ne'
      have h_ne_zero_hyp_1054 : Θ ≠ 0 := h_le_hyp_6660.ne'
      rw [hθ, convexMeasureDef_182]; exact le_of_eq (by field_simp)
    card_norm_exists_of_matrix_lem := by
      have h_dvd_hyp_98 : (convexMeasureDef_216 Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_3220
      exact_mod_cast h_dvd_hyp_98
    artin_galois_le_lem_1336 := by exact_mod_cast prop_fld_1940
    mvpoly_poly_le_lem_180 := h_mem_hyp_2636
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [convexMeasureDef_768, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [convexMeasureDef_768]; omega
      · simp only [convexMeasureDef_768]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)
    log_le_fld_46 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    convex_measure_le_lem_750 := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) h_step_hyp_16312)
    log_abs_sum_mem_lem_4 := by rw [F.t_eq]; field_simp
    convex_measure_le_lem_2478 := by rw [convexMeasureDef_182]; nlinarith only [h_le_hyp_3220, infPlaceFinPlaceDiscrDef]
    matrix_linear_le_lem_810 := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * artinGaloisDef_1328 + 10) := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by omega))
      calc (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * artinGaloisDef_1328 + 10) := F.matrix_linear_le_lem_810
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, infPlaceFinPlaceDiscrDef]
    combinatorics_graph_le_lem_480 := val_fld_6672
    combinatorics_graph_le_lem_1412 := F.combinatorics_graph_le_lem_1412
    val_fld_5384 := by
      rw [logSqrtDef_4, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    prop_fld_518 := F.prop_fld_518
    prop_fld_566 := convex_measure_le_lem_1284 (by linarith) (Nat.cast_nonneg _) F.mvpoly_poly_le_lem_180 F.prop_fld_518 F.val_fld_2032 (by omega)
    m_le_n := H.combinatorics_graph_le_lem_680
    prop_fld_996 := H.prop_fld_996
    core_arithmetic_le_lem_2532 := H.core_arithmetic_le_lem_2532
    floor := by linarith only [h_le_hyp_1410, hl, mul_le_mul_of_nonneg_right hcc h_log_le_hyp_614]
    val_fld_6600 := by
      have h2 : (artinGaloisDef_1328 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) h_log_le_hyp_614
      linarith only [H.floor, h2]
    ceil := by linarith
    prop_fld_696 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_log_le_hyp_884.le
      linarith
    core_arithmetic_le_lem_4808 := h_le_hyp_11138
    combinatorics_graph_le_lem_680 := by
      have h_abs_hyp_162 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.finrank_le_lem_122, h_abs_hyp_162, h_le_hyp_7448]
    prop_fld_1450 := by linarith
    log_fld_6 := log_le_lem_1270 (by linarith) (by linarith) h_le_hyp_14978
      (le_trans (by exact_mod_cast (by omega : 4 * artinGaloisDef_1328 + 21 ≤ c)) h_le_hyp_8246)
    rat := convex_measure_prop_lem_1448 h_step_hyp_26740 (by have := F.core_arithmetic_le_lem_686; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822) (by omega)).trans H.env.prop_fld_1558)
    prop_fld_1846 := inv_anti₀ val_fld_2864 val_fld_6406
    prop_fld_1798 := by linarith only [h_le_hyp_14146, sq_nonneg sc.T]
    prop_fld_2262 := by
      have val_fld_3692 : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ val_fld_2864.le sc.polynomial_rings_le_lem_1844 5
      have h_le_hyp_6742 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      linarith only [val_fld_3692, h_le_hyp_6742, h_le_hyp_14146, val_fld_6406, h_le_hyp_13692]
    sqrt_fld_4 := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right h_le_hyp_10286 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, h_le_hyp_2042]
    val_fld_5918 := by linarith only [h_le_hyp_11138, h_step_hyp_58010, val_fld_6406]
    log_le_fld_78 := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.log_le_lem_1572, h_le_hyp_4336, h_le_hyp_6660]
    prop_fld_202 := by
      have h_step_hyp_53286 : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [h_step_hyp_53286, H.core_arithmetic_le_lem_2186, this]
    prop_fld_1050 := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_10286
        (by have : (0 : ℝ) ≤ artinGaloisDef_1328 := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    core_arithmetic_le_lem_1444 := H.core_arithmetic_le_lem_1444 }

theorem convex_measure_prop_of_card_lem_12 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    ConvexMeasureStruct18 matrixDef_284 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := by have := F.core_arithmetic_le_lem_686; norm_num at this; linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_hyp_11988 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_le_hyp_4388]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.prop_fld_726
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_step_hyp_29554 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.prop_fld_500, h_step_hyp_58010]
  have h_step_hyp_40234 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have val_fld_6406 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_14146 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_step_hyp_40234 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.prop_fld_538 3 (by omega)) h_step_hyp_29554 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_le_hyp_11138 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_step_hyp_11988 (by positivity)).trans F.prop_fld_500
  have h_le_hyp_1410 := H.log_le_fld_48 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_le_hyp_1410
  exact {
    val_fld_6058 := F.val_fld_6058
    prop_fld_242 := H.prop_fld_996.trans H.core_arithmetic_le_lem_2532
    core_arithmetic_le_lem_2532 := H.core_arithmetic_le_lem_2532
    polynomial_rings_exists_lem_300 := H.env.polynomial_rings_exists_lem_300
    tot_deg_le_lem_36 := H.env.tot_deg_le_lem_36.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
    abelian_heights_eq_lem_2442 := H.abelian_heights_eq_lem_2442
    coreArithmeticDef_804 := H.coreArithmeticDef_804
    val_le_lem_24 := H.val_le_lem_24
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg val_fld_5822)
      linarith only [h_le_hyp_1410, this, h_log_le_hyp_884]
    ceil := by linarith
    prop_fld_696 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_log_le_hyp_884.le
      linarith
    core_arithmetic_le_lem_4808 := h_le_hyp_11138
    rat := convex_measure_prop_lem_1448 h_step_hyp_26740 (by have := F.core_arithmetic_le_lem_686; have := F.prop_fld_538 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822) (by omega)).trans H.env.prop_fld_1558)
    prop_fld_1798 := by linarith only [h_le_hyp_14146, sq_nonneg sc.T]
    val_fld_5918 := by linarith only [h_le_hyp_11138, h_step_hyp_58010, val_fld_6406]
    core_arithmetic_le_lem_1444 := H.core_arithmetic_le_lem_1444 }

theorem convex_measure_prop_of_sum_lem_34 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (ConvexMeasureStruct100 artinGaloisDef_1328 (Θ ^ 4) w sc h η m f (convexMeasureDef_216 Θ) (convexMeasureDef_768 (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))
    (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (convexMeasureDef_182 h Θ) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (ConvexMeasureStruct18 matrixDef_284 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨convex_measure_prop_of_card_lem artinGaloisDef_1328 matrixDef_284 cS c₁ hc₁ c hc hm H F, convex_measure_prop_of_card_lem_12 artinGaloisDef_1328 matrixDef_284 cS c₁ hc₁ c hc hm H F⟩

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
