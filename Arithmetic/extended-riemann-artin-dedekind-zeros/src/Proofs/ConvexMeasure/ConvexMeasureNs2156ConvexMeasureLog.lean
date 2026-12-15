module
public import Proofs.ConvexMeasure.MatrixLinearNs28InjLe22
public import Proofs.ConvexMeasure.BelowConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_inj_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (h_step_hyp_40896 : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (h_log_le_hyp_632 : Real.log N ≤ Θ)
    (h_log_height_hyp_12 : Real.log sc.T ≤ Θ) (v : Node2) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_hyp_17040 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_le_hyp_6660
  have h_log_le_hyp_672 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [h_step_hyp_60346]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (supp_coeff_le_of_mvpoly_poly_lem_80 x α).trans ?_
    have prop_fld_2190 : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_40896 m
    have h_card_le_hyp_188 : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have h_le_hyp_5472 : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_card_le_hyp_188 C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [h_step_hyp_60346]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have h_log_le_hyp_354 : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have matrix_linear_eq_lem_9940 : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [h_step_hyp_60346, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have matrix_linear_eq_lem_662 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have matrix_linear_eq_lem_8308 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) h_log_le_hyp_672 (by linarith)
    have core_arithmetic_eq_lem_18972 : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) h_log_le_hyp_672 (by linarith)
    have h_eq_hyp_5750 : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [h_step_hyp_62168]; nlinarith only [hΘ]
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 h_log_le_hyp_354 h_ne_zero_hyp_608 (by positivity)
    have matrix_linear_eq_lem_9940 : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [h_step_hyp_62168]; nlinarith only [pow_pos h_le_hyp_6660 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr val_fld_2864
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_hyp_59250]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]; linarith
  have h := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h1 hR' v (mvpolyPolyDef_574 v) hσ h_lt_hyp_2044 hδ hδ₁
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_step_hyp_59250]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_step_hyp_22640 : Real.log σ ≤ 2 + 2 * Θ := by
    rw [h_step_hyp_62168, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have h_lt_hyp_74 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_le_hyp_160 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_le_hyp_830 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have linear_recurrence_eq_lem_486 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm linear_recurrence_eq_lem_486 (by rw [hL]; positivity) (by positivity)
    have linear_recurrence_eq_lem_320 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_500 (by rw [hL]; positivity) (by norm_num)
    have linear_recurrence_eq_lem_844 : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [h_step_hyp_62168]; ring
    have linear_recurrence_eq_lem_372 : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have core_arithmetic_le_of_matrix_zmod_lem : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hϖ.le
      linarith
    linarith
  have h_sum_hyp_8 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_step_hyp_59250]; field_simp
    rw [this]
    calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right h_step_hyp_22396 (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hrange, hd.trans h_sum_hyp_8⟩

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156
