module
public import Proofs.ConvexMeasure.ConvexMeasureNs1030ConvexMeasure270
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ArtinGaloisNs38

theorem convex_measure_eq_lem_3400 {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) * (convexMeasureDef_276 β r : ℝ≥0)⁻¹) •
        CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0) (ConvexMeasureNs1030.IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240) α =
      Real.toNNReal (convexMeasureDef_756 h) • coreArithmeticDef_1914 (convexMeasureDef_68 β r) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η) := by
  have hρ : (convexMeasureDef_276 β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast (show convexMeasureDef_276 β r ≠ 0 by omega)
  have hc : Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) * (convexMeasureDef_276 β r : ℝ≥0)⁻¹ = Real.toNNReal (convexMeasureDef_756 h) := by
    rw [mul_comm (convexMeasureDef_756 h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.mp l.isLt
  simp only [CoreArithmeticNs32.IsZmodEqPred6, ConvexMeasureNs1030.IsConvexMeasureExistsPred54, ConvexMeasureNs1030.convexMeasureDef_270, AbelianHeightsNs136.convex_measure_eq_lem_2594, ArtinGaloisNs38.coreArithmeticDef_1914, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((convexMeasureDef_68 β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
