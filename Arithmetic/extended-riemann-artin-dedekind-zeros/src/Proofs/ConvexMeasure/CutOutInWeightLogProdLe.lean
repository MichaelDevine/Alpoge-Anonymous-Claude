module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem log_prod_le_lem_4 : IsInjNeZeroPred primeDef_168 (0, 1) := by
  unfold IsInjNeZeroPred primeDef_168
  decide

theorem convex_measure_prop_of_log_prod_lem {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S') :
    TensorLiouvilleNs16 (convexMeasureDef_618 h q' R₀ Y) S' 2 (2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (convexMeasureDef_68 β r : ℝ) + 2 * r := by positivity
  have ht : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    unfold convexMeasureDef_756 convexMeasureDef_276
    push_cast
    positivity
  have h_step_hyp_4362 : ∀ v : Fin 3, TensorLiouvilleNs16 (convex_measure_eq_lem_6218 (some (primeDef_168 v)) q' Y) S' 2 0 := by
    intro v
    have h1 := CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q' := fun _ : ArtinGaloisNs1314 Φ β r => q') (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) Y) hS
    have h2 := PolynomialRingsNs52.convex_measure_prop_lem_350 ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) h1
    unfold convex_measure_eq_lem_6218
    convert h2 using 1
    · unfold convexMeasureDef_276
      push_cast
      field_simp
    · simp
  have hc := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_20 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num)
    (t := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r)) (by simpa using ht) R₀ h_step_hyp_4362
  unfold convexMeasureDef_618
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end ArtinDedekindLSeries.CutOutInWeight
