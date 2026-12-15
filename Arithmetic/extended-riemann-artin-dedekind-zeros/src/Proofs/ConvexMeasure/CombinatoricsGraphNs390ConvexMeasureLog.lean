module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.BelowConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234.CombinatoricsGraphNs390

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_inj_lem_16 : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ) (C : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 → C₀ ≤ C →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : Node2,
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 C h_step_hyp_45532 hC 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := h_step_hyp_45532.core_arithmetic_le_lem_686
  have hm1 : 1 ≤ m := h_step_hyp_45532.prop_fld_1336
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_hyp_45532.prop_fld_800) h_step_hyp_45532.r_le
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := h_step_hyp_45532.val_fld_5624
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_step_hyp_45532.val_fld_4342]
    have := g.val_fld_5168
    positivity
  have h_step_hyp_4288 : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := h_step_hyp_45532.ε_pos
    have prop_fld_734 : ε ≤ 1 / 10 := h_step_hyp_45532.card_le_lem_534
    have h_dvd_hyp_98 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h_dvd_hyp_98
    have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := h_step_hyp_45532.convex_measure_le_lem_1188
    have h_le_hyp_10528 : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log val_fld_2864 h_le_hyp_10528).trans h_step_hyp_45532.log_le_fld_50
  set h_step_hyp_57656 : ℝ := max IsMatrixLinearNePred4 1 with h_abs_hyp_104
  have h1 : 1 ≤ h_step_hyp_57656 := le_max_right _ _
  have hR' : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ h_step_hyp_57656 := fun x α => (h_abs_hyp_42 x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with h_step_hyp_62168
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_hyp_57656) ≤ σ ^ 2 := by
    have h_log_hyp_218 : Real.log h_step_hyp_57656 ≤ Θ ^ 2 := by
      rcases le_total IsMatrixLinearNePred4 1 with h | h
      · rw [h_abs_hyp_104, max_eq_right h, Real.log_one]; positivity
      · rw [h_abs_hyp_104, max_eq_left h]; exact h_step_hyp_37910
    have h_log_le_hyp_540 : Real.log (3 * h_step_hyp_57656) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * h_step_hyp_57656) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_hyp_57656) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_log_le_hyp_540 h_ne_zero_hyp_608 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have matrix_linear_eq_lem_9940 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have matrix_linear_eq_lem_662 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_hyp_62168]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr val_fld_2864
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]; nlinarith
  have h := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h1 hR' v (mvpolyPolyDef_574 v) hσ h_lt_hyp_2044 hδ hδ₁
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_step_hyp_59250]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_step_hyp_22640 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_hyp_74 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_le_hyp_160 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_le_hyp_830 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_step_hyp_62168] at h_step_hyp_22640; nlinarith
  have hrange : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have linear_recurrence_eq_lem_486 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_ne_zero_hyp_1368 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_le_hyp_6188 linear_recurrence_eq_lem_486 (by positivity) (by positivity)
    have linear_recurrence_eq_lem_320 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_500 (by positivity) (by norm_num)
    have linear_recurrence_eq_lem_844 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_step_hyp_62168]; ring
    have linear_recurrence_eq_lem_372 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have core_arithmetic_le_of_matrix_zmod_lem : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hϖ.le
      linarith
    linarith
  have h_sum_hyp_8 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_step_hyp_59250]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hrange, hd.trans h_sum_hyp_8⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234.CombinatoricsGraphNs390
