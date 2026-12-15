module
public import Proofs.ConvexMeasure.MatrixLinearNs28InjLe22
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m CoreArithmeticNs3984 C : ℕ} [NeZero CoreArithmeticNs3984] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (h_log_le_hyp_366 : Real.log CoreArithmeticNs3984 ≤ Θ) (h_log_height_hyp_12 : Real.log sc.T ≤ Θ) :
    (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m 0 v) id
        (convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_hyp_318 : sc.T ≠ 0 := val_fld_2864.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr val_fld_2864
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_4984 : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : towerBound → MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984, MatrixLinearNs1134 X → PlacedTensorLiouville.MatrixLinearNs370.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) = CoreArithmeticNs3984 ^ κ := by
      simp [MatrixLinearNs2330, MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ CoreArithmeticNs3984 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne CoreArithmeticNs3984)
    have h_ne_zero_hyp_608 : 0 ≤ Real.log CoreArithmeticNs3984 := Real.log_nonneg hN1
    calc PlacedTensorLiouville.MatrixLinearNs370.H X ≤ Real.log (Fintype.card (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)) :=
          log_card_sum_le_lem_20 hX.1
      _ = κ * Real.log CoreArithmeticNs3984 := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ h_log_le_hyp_366 h_ne_zero_hyp_608 h_le_hyp_6660
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have h_le_hyp_14694 : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [h_step_hyp_59250]; exact div_pos he0 h_le_hyp_14694
  have h_mem_hyp_3950 : δ ≤ (sc.T)⁻¹ := by
    rw [h_step_hyp_59250]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := h_mem_hyp_3950.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_step_hyp_45270 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [h_step_hyp_59250, mul_div_assoc', div_le_div_iff₀ h_le_hyp_14694 (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [h_step_hyp_59250]; field_simp
    rw [this, Real.log_div (mul_pos h_eq_hyp_4984 h_le_hyp_14694).ne' he0.ne', Real.log_mul h_eq_hyp_4984.ne' h_le_hyp_14694.ne', Real.log_inv]
    ring
  have h_log_le_hyp_806 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_eq_hyp_4984
  have h_lt_hyp_74 : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos h_le_hyp_14694
  have h_ne_zero_hyp_1368 : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) h_ne_zero_hyp_1368
  have h_card_le_hyp_374 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have h_le_hyp_1496 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hϖ.le
    linarith
  have h_le_hyp_9916 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg h_le_hyp_6660 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)))
      ((mvpolyPolyDef_574 v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((mvpolyPolyDef_574 v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    ArtinDedekindLSeries.Below.combinatorics_graph_eq_of_log_abs_lem (w := w) (m := 0) v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) (mvpolyPolyDef_574 v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
    have hρ : ((absDef_550 m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [absDef_550]
    obtain ⟨u₀, h_ne_zero_hyp_810, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (mvpolyPolyDef_574 v) • ((absDef_550 m 0 v) • y), ?_, ?_⟩
    · refine (h_ne_zero_hyp_810.box ((hy.range.smul (absDef_550 m 0 v)).smul (mvpolyPolyDef_574 v))).mono ?_
      have k : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (((absDef_550 m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul h_step_hyp_22396 (mul_le_mul (hρ.trans hm) h_card_le_hyp_374 hr0 h_le_hyp_6660) (mul_nonneg (absDef_550 m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((mvpolyPolyDef_574 v) • ((convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)).Y X ⊞₂
          (absDef_550 m 0 v) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))) ≤ _
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      have e1 : dist u₀ ((mvpolyPolyDef_574 v) • (convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((mvpolyPolyDef_574 v) • ((absDef_550 m 0 v) • y)) ((mvpolyPolyDef_574 v) • ((absDef_550 m 0 v) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))) ≤
          ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (((absDef_550 m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_37684 (absDef_550 m 0 v).2) (mvpolyPolyDef_574 v).2
      have k : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (((absDef_550 m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul h_step_hyp_22396 (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (absDef_550 m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ _
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_one, one_mul]
      exact h_step_hyp_37684.trans h_mem_hyp_3950

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156
