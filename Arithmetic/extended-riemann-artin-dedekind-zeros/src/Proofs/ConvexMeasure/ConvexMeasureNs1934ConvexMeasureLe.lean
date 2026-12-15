module
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs840LogLeInj
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs1934

open ArtinDedekindLSeries.Filter
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_2316 {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem convex_measure_le_lem_2986 (sc : CoreArithmeticNs3364) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have mvpoly_poly_submodule_exists_lem_6 : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg val_fld_2864.le, ← Real.sqrt_eq_rpow, div_le_iff₀ val_fld_2864]
    have h_sum_hyp_338 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ mvpoly_poly_submodule_exists_lem_6.ne']; exact h_sum_hyp_338
  exact h2.trans h1

theorem convex_measure_le_lem_3160 (sc : CoreArithmeticNs3364) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr val_fld_2864.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem log_le_lem_1090 {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (h_mem_hyp_3554 : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem log_le_lem_1500 {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (h_step_hyp_25724 : Real.log A ≤ Θ) (val_fld_5610 : 1 ≤ C)
    (h_step_hyp_40896 : (C : ℝ) ≤ Θ) (h_le_hyp_2576 : 1 ≤ κ) (h_le_hyp_4042 : κ ≤ Θ) (hj1 : 1 ≤ j) (h_step_hyp_8182 : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have h_le_hyp_14062 : (1 : ℝ) ≤ C := by exact_mod_cast val_fld_5610
  have h_lt_hyp_1314 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h_coeff_eq_zero_hyp : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 h_lt_hyp_1314
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ h_le_hyp_14062
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ h_coeff_eq_zero_hyp
  have h_eq_hyp_2550 : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le h_eq_hyp_2550 hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos h_eq_hyp_2550).ne'
  have polynomial_rings_not_lem_24 : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have convexMeasureDef_106 : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 polynomial_rings_not_lem_24
  have polynomial_rings_le_lem_1608 : A ≠ 0 := by linarith
  have polynomial_rings_le_lem_1756 : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) convexMeasureDef_106, Real.log_mul n1 polynomial_rings_not_lem_24, Real.log_mul polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756, Real.log_pow, Real.log_pow]
  have core_arithmetic_le_lem_1308 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_step_hyp_906 : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_hyp_130 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul h_le_hyp_4042 h_step_hyp_8182 (by linarith) (by linarith)
    nlinarith
  have h_log_le_hyp_528 : 0 ≤ Real.log C := Real.log_nonneg h_le_hyp_14062
  have h_log_le_hyp_566 : 0 ≤ Real.log (κ * j) := Real.log_nonneg h_coeff_eq_zero_hyp
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul h_step_hyp_8182 h_step_hyp_906 h_log_le_hyp_528 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul h_step_hyp_40896 h_log_hyp_130 h_log_le_hyp_566 (by linarith)
  have witt_subspace_eq_lem_336 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have core_arithmetic_exists_lem_182 : Θ ≤ Θ ^ 3 := by nlinarith
  have matrix_linear_ne_zero_lem_334 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have core_arithmetic_exists_lem_1208 : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem convex_measure_le_of_log_ncard_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 Θ δ : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4)
    (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hΘ : 100 ≤ Θ) (h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (h_eq_hyp_6198 : Real.log (3 * IsMatrixLinearNePred4) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h_log_le_hyp_408 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : towerBound → MatrixLinearNs2330 𝓔 N) (hX : MatrixLinearNs1134 X) :
    ∃ u : w.A.M.F, ConvexMeasureExactNs u (Θ ^ 8) ∧ dist u (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_le_hyp_2042 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_le_hyp_11494 : 0 < σ := by linarith
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H X ≤ σ ^ 2 := by
    have hb := ArtinDedekindLSeries.Filter.ConvexMeasureNs840.log_le_of_inj_abs_lem hinj h1 hR X hX
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_card_le_hyp_188 h_eq_hyp_6198 h_ne_zero_hyp_608 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have matrix_linear_eq_lem_9940 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, h_step_hyp_37684⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul h_le_hyp_11494.ne' (inv_pos.mpr hδ).ne']
  have h_step_hyp_22640 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_hyp_11494
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have core_arithmetic_eq_lem_23628 : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) core_arithmetic_eq_lem_23628
    _ = Θ ^ 8 := by ring

theorem convex_measure_prop_of_log_inj_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 Θ δ : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4)
    (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (h_le_hyp_6188 : (m : ℝ) ≤ Θ)
    (h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (h_eq_hyp_6198 : Real.log (3 * IsMatrixLinearNePred4) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h_log_le_hyp_408 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : Node2) (X : towerBound → MatrixLinearNs2330 𝓔 N) (hX : MatrixLinearNs1134 X) :
    ∃ u : w.A.M.F, ConvexMeasureExactNs u (Θ ^ 10) ∧ dist u ((convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y X) ≤ δ := by
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_le_hyp_2042 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_le_hyp_11494 : 0 < σ := by linarith
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ σ ^ 2 := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_card_le_hyp_188 h_eq_hyp_6198 h_ne_zero_hyp_608 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have matrix_linear_eq_lem_9940 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have prop_fld_1244 : 0 < δ / m := div_pos hδ hm0
  have h_le_hyp_13390 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h1 hR v 1 hσ1 h_lt_hyp_2044 prop_fld_1244 h_le_hyp_13390
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos h_le_hyp_11494 hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul h_le_hyp_11494.ne' hm0.ne']
  have h_step_hyp_22640 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_hyp_11494
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have linear_recurrence_eq_lem_486 : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_ne_zero_hyp_1368 : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h_le_hyp_4530
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul h_le_hyp_6188 linear_recurrence_eq_lem_486 h_ne_zero_hyp_1368 (by linarith)
    have linear_recurrence_eq_lem_320 : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have linear_recurrence_eq_lem_844 : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have artin_galois_ne_zero_lem_828 : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [artin_galois_ne_zero_lem_828]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs1934

