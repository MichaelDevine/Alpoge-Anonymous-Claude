module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs932

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_lem_778 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ) (C : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : Node2,
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs1586 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 C h_step_hyp_45532 N₁ _
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_step_hyp_45532.val_fld_4342]
    have := g.val_fld_5168
    positivity
  set L : ℝ := Real.log (Fintype.card (MatrixLinearNs1586 κ m → ZMod N₁)) with h_log_abs_hyp_20
  have h_le_hyp_4022 : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with h_step_hyp_62168
  have hσ : 1 ≤ σ := by linarith
  have h_step_hyp_30130 : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with h_step_hyp_59250
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h_lt_hyp_894 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  intro X hX
  obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := X) hX.1 hσ hδ hδ₁ ((log_card_sum_le_lem_20 hX.1).trans h_step_hyp_30130)
  refine ⟨mvpolyPolyDef_574 v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (mvpolyPolyDef_574 v)
    refine ConvexMeasureExactNs.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have h_step_hyp_50124 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 h_lt_hyp_894
    calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_22396 h_step_hyp_50124) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (mvpolyPolyDef_574 v • ((m : ℝ≥0) • y)) (mvpolyPolyDef_574 v • ((m : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)) ≤ (sc.T)⁻¹
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h_step_hyp_45270 : ((m : ℝ≥0) : ℝ) * dist y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left h_step_hyp_37684 hm0
    have h_le_hyp_12512 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [h_step_hyp_59250, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul h_step_hyp_22396 (h_step_hyp_45270.trans h_le_hyp_12512) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs932
