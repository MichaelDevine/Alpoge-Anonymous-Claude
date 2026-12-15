module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3184ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs158

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_le_lem_716 {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have h_le_hyp_12680 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos h_le_hyp_12680 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos h_le_hyp_12680 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos h_le_hyp_12680 8)]; linarith
  have h_mvpoly_poly_hyp_42 : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have h_log_hyp_372 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos h_le_hyp_12680 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt h_le_hyp_12680.le
  have h_le_hyp_7788 := Real.sqrt_pos.2 h_le_hyp_12680
  have val_fld_1682 : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos h_le_hyp_7788
    rw [Real.log_sqrt h_le_hyp_12680.le] at this
    linarith
  have h_sqrt_le_hyp_66 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_66 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt h_le_hyp_12680.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left val_fld_1682 hP0.le
  have linear_recurrence_eq_lem_228 : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have linear_recurrence_eq_lem_836 : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 h_le_hyp_12680).le
    linarith
  have linear_recurrence_eq_lem_360 : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [h_log_hyp_372]
  nth_rewrite 2 [h_mvpoly_poly_hyp_42]
  linarith

theorem convex_measure_le_lem_3818 (β : ℝ) (r : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) : (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
  have h : ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) ≤ (convexMeasureDef_276 β r : ℝ≥0) := by
    exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_276 β r by unfold convexMeasureDef_276; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold convexMeasureDef_380
  exact_mod_cast this

theorem sum_le_lem_1260 (β : ℝ) (r : ℕ) : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => convex_measure_le_lem_3818 β r l).trans ?_
  simp

theorem convex_measure_prop_lem_410 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : Node2) (q' : ℕ) [NeZero q'] (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) :
    coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) v q' Y) ≤ coreArithmeticDef_414 Y := by
  have h1 := ArtinDedekindLSeries.CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 (w := w) (q := fun _ : ArtinGaloisNs1314 Φ β r => q) (q' := fun _ : ArtinGaloisNs1314 Φ β r => q')
    v (2 * r : ℝ≥0) (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) Y)
  rw [ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3184.convex_measure_eq_lem_2230] at h1
  unfold convex_measure_eq_lem_6218
  rw [ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3184.convex_measure_eq_lem_2230]
  have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by
    have : 0 < convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem log_sqrt_le_lem_58 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (h_prod_ne_zero_hyp_6 : 0 ≤ W) (val_fld_3716 : W ≤ r' + 1) (hr : ConvexMeasureStruct30 S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have h_le_hyp_4056 := hr.prop_fld_2148
  have h_le_hyp_9148 := hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have val_fld_3424 := hr.prop_fld_560
  have h_le_hyp_1344 := hr.prop_fld_1016
  have h_le_hyp_12680 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr h_le_hyp_12680) h_le_hyp_9148
  have h_log_hyp_282 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_le_hyp_12680]; linarith [Real.exp_one_lt_d9]
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_hyp_62912 : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with h_step_hyp_60346
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with h_step_hyp_53260
  have h_log_hyp_334 : A ≤ A * Real.log S₁ := le_mul_of_one_le_right h_ne_zero_hyp_1368 h_log_hyp_282
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with h_step_hyp_21066
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_le_hyp_6334 : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have h_eq_hyp_8844 : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with h_step_hyp_62168
  have h_step_hyp_11666 : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [h_step_hyp_11666]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have h_step_hyp_57380 : σ ≤ (r' + 1) * A := by rw [h_step_hyp_11666]; exact mul_le_mul_of_nonneg_right h_eq_hyp_8844 h_ne_zero_hyp_1368
  have h_step_hyp_9322 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_hyp_1722 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_ne_zero_hyp_1326 : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have h_le_hyp_2060 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := log_le_lem_716 h_le_hyp_2060 val_fld_3424
  have h_step_hyp_532 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_hyp_372
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_532
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_532
  have coreArithmeticDef_2204 : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_532
  have h_step_hyp_3686 : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right val_fld_3716 hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have matrix_linear_eq_lem_9940 : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have matrix_linear_eq_lem_662 : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg h_prod_ne_zero_hyp_6 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have matrix_linear_eq_lem_9940 : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have h_val_hyp_200 : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ prop_fld_1244]; rw [div_le_iff₀ h_le_hyp_12680] at h_le_hyp_9148; linarith
  have h_le_hyp_8790 : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_log_height_hyp_40 : σ ≤ S₁ := by linarith
  have h_step_hyp_17474 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul h_log_height_hyp_40 h_val_hyp_200 (one_div_pos.mpr prop_fld_1244).le h_le_hyp_12680.le
  have h_log_le_hyp_740 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) prop_fld_1244) h_step_hyp_17474
    rw [Real.log_pow] at this; push_cast at this; linarith
  have linear_recurrence_eq_lem_486 : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have linear_recurrence_eq_lem_500 : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right h_step_hyp_57380 (by linarith)
  have linear_recurrence_eq_lem_320 : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_hyp_41104 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have linear_recurrence_eq_lem_844 : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left h_step_hyp_41104 (by linarith)
  have linear_recurrence_eq_lem_372 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have core_arithmetic_le_of_matrix_zmod_lem : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have core_arithmetic_eq_lem_21820 : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, h_log_height_hyp_40, by linarith, by linarith, by linarith, by linarith, h_step_hyp_41104⟩

theorem convex_measure_le_lem_702 {t K r' X B R δ o R₀ h_step_hyp_31444 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (h_le_hyp_5738 : R + δ ≤ X) (h_step_hyp_41104 : h_step_hyp_31444 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * h_step_hyp_31444 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left h_le_hyp_5738 (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have linear_recurrence_eq_lem_228 : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have linear_recurrence_eq_lem_836 : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have linear_recurrence_eq_lem_360 : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * h_step_hyp_31444 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have linear_recurrence_iff_lem_14 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem convex_measure_prop_of_log_abs_lem_4 {t K MatrixLinearNs730 B r' ν o δ R₀ ConvexMeasureNs670 MatrixLinearNs1324 h_step_hyp_7146 MatrixLinearNs2022 h_sum_mem_hyp_12 M ConvexMeasureNs386 PolynomialRingsNs2206 linear_recurrence_eq_lem_320 : ℝ} (prop_fld_1940 : linear_recurrence_eq_lem_320 = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|MatrixLinearNs730| + 1) ≤ K) (hB : 1 ≤ B) (val_fld_2436 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (h_step_hyp_54720 : 0 ≤ MatrixLinearNs1324) (h_le_hyp_7432 : 0 ≤ ConvexMeasureNs386) (val_fld_1586 : ConvexMeasureNs386 ≤ 7 / 5)
    (h_log_le_hyp_662 : 0 ≤ PolynomialRingsNs2206) (val_fld_2546 : PolynomialRingsNs2206 ≤ 2 * Real.log (2 * R₀)) (h_sum_le_hyp_52 : 0 ≤ h_sum_mem_hyp_12) (prop_fld_1538 : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (h_le_hyp_9800 : h_sum_mem_hyp_12 ≤ 3 * M ^ 2)
    (h_step_hyp_56438 : MatrixLinearNs2022 ≤ 3 * (t * (ConvexMeasureNs670 + (r' + 1) * MatrixLinearNs1324 + 3 * MatrixLinearNs1324)))
    (hF : h_step_hyp_7146 ≤ MatrixLinearNs2022 + MatrixLinearNs730 * linear_recurrence_eq_lem_320 ^ 2 * ConvexMeasureNs386 * h_sum_mem_hyp_12 + MatrixLinearNs730 * linear_recurrence_eq_lem_320 * R₀ * PolynomialRingsNs2206) :
    h_step_hyp_7146 / (linear_recurrence_eq_lem_320 * t) ≤ ConvexMeasureNs670 + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * MatrixLinearNs1324 := by
  subst prop_fld_1940
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg MatrixLinearNs730]
  have h_log_le_hyp_488 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have h_mem_hyp_2608 : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_eq_hyp_9442 : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self prop_fld_1538 h_eq_hyp_9442
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← val_fld_2436]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have val_fld_2864 : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) h_mem_hyp_2608
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have val_fld_1100 : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * MatrixLinearNs1324 * ((r' + 1) + 3) ≤ t * MatrixLinearNs1324 * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) h_step_hyp_54720)
  have f2 : MatrixLinearNs730 * (9 * ConvexMeasureNs386 * h_sum_mem_hyp_12) ≤ |MatrixLinearNs730| * (9 * ConvexMeasureNs386 * h_sum_mem_hyp_12) :=
    mul_le_mul_of_nonneg_right (le_abs_self MatrixLinearNs730) (mul_nonneg (mul_nonneg (by norm_num) h_le_hyp_7432) h_sum_le_hyp_52)
  have linear_recurrence_eq_lem_228 : ConvexMeasureNs386 * h_sum_mem_hyp_12 ≤ 7 / 5 * h_sum_mem_hyp_12 := mul_le_mul_of_nonneg_right val_fld_1586 h_sum_le_hyp_52
  have linear_recurrence_eq_lem_836 : |MatrixLinearNs730| * (9 * ConvexMeasureNs386 * h_sum_mem_hyp_12) ≤ |MatrixLinearNs730| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have linear_recurrence_eq_lem_360 : 4574 * |MatrixLinearNs730| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg MatrixLinearNs730]) val_fld_2864
  have linear_recurrence_iff_lem_14 : MatrixLinearNs730 * (3 * R₀ * PolynomialRingsNs2206) ≤ |MatrixLinearNs730| * (3 * R₀ * PolynomialRingsNs2206) :=
    mul_le_mul_of_nonneg_right (le_abs_self MatrixLinearNs730) (mul_nonneg (by linarith) h_log_le_hyp_662)
  have matrix_linear_eq_zero_lem_944 : |MatrixLinearNs730| * (3 * R₀ * PolynomialRingsNs2206) ≤ |MatrixLinearNs730| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val_fld_2546 (by linarith)) (abs_nonneg _)
  have core_arithmetic_eq_lem_2278 : 6 * |MatrixLinearNs730| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg MatrixLinearNs730]) (mul_nonneg (by linarith) h_log_le_hyp_488)
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs158

