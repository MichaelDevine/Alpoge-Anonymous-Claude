module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs370Inj114Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1586
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_zmod_lem_296 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α))
    (t : ℝ≥0) {Z : towerBound → σ → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ConvexMeasureConeNs14 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  have hx : ConvexMeasureConeNs14 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z) := (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).2 Z IsConvexMeasureExistsPred82
  have hf : ConvexMeasureConeNs2 Z (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z) := AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S ha IsConvexMeasureExistsPred82
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
    exact hx
  · have hd := MatrixLinearNs2036.matrix_linear_prop_lem_840 (W := W) IsConvexMeasureExistsPred82 ⟨hx.smul t⁻¹, (closed_abs_eq_lem_2 Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [convex_measure_eq_lem_5054, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1586
