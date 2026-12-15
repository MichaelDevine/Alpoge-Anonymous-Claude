module

public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs976

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem convex_measure_prop_of_log_prod_lem_6 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (v : Node2) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁)
    (hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ σ ^ 2) (h_mem_hyp_3278 : (convexMeasureDef_276 β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (convexMeasureDef_276 β r : ℝ) * R + 20 * ((convexMeasureDef_276 β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (convexMeasureDef_276 β r : ℝ) + 3 ≤ S₁)
    (hD : (convexMeasureDef_276 β r : ℝ) * D + ((convexMeasureDef_276 β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : WittSubspaceNs42 Y R D o) :
    WittSubspaceNs42 (convex_measure_eq_lem_6218 (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.prop_fld_2226
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by have := hr.prop_fld_2148; positivity) hr.prop_fld_1112
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.prop_fld_1016; positivity
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_hyp_48934 : (convexMeasureDef_276 β r : ℝ) = (convexMeasureDef_68 β r : ℝ) + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_11036 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  rw [h_step_hyp_48934] at h_mem_hyp_3278 hR hD
  have h_lt_hyp_894 : (0 : ℝ) < (convexMeasureDef_68 β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have h_norm_le_hyp_162 : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := convex_measure_prop_of_zmod_lem_308 hr (convexMeasureDef_276 β r : ℝ≥0) (by simpa [h_step_hyp_48934] using h_mem_hyp_3278) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [h_step_hyp_48934] at h1
  have h2 := ArtinDedekindLSeries.CoreArithmeticNs32.log_card_le_lem_26 (q' := fun _ : ArtinGaloisNs1314 Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ h_step_hyp_15786 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := convex_measure_prop_of_zmod_lem_308 hr ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [h_step_hyp_48934]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 2 * r by linarith)
      linarith [hr.prop_fld_2148]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [h_step_hyp_48934] at h3
  refine witt_subspace_prop_lem_1006 h3 ?_ ?_ ?_
  · have key : ((convexMeasureDef_68 β r : ℝ) + 2 * r) * R + δ + 20 * ((convexMeasureDef_68 β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (convexMeasureDef_68 β r : ℝ) + 2 ≤ ((convexMeasureDef_68 β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 h_lt_hyp_894.le]
    have := (inv_mul_le_iff₀ h_lt_hyp_894).2 key
    nlinarith
  · have key : ((convexMeasureDef_68 β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((convexMeasureDef_68 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((convexMeasureDef_68 β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg h_ne_zero_hyp_844 hK]
    have := (inv_mul_le_iff₀ h_lt_hyp_894).2 key
    nlinarith
  · have key : ((convexMeasureDef_68 β r : ℝ) + 2 * r) * o + δ + (2 * ((convexMeasureDef_68 β r : ℝ) + 2 * r) + (convexMeasureDef_68 β r : ℝ) + 3) * δ ≤
        ((convexMeasureDef_68 β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 h_lt_hyp_894.le, mul_nonneg h_ne_zero_hyp_844 prop_fld_1244.le]
    have := (inv_mul_le_iff₀ h_lt_hyp_894).2 key
    nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs976
