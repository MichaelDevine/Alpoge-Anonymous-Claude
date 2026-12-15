module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.ConvexMeasureNs1226ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem convex_measure_eq_of_zmod_lem_218 (h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)) (h_step_hyp_50368 : ZmodLogZmodStruct w sc q' (fun m μ => a m μ - θ))
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    absDef_484 Z (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ h_step_hyp_50368.Y X') = h_step_hyp_55514.Y Z := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  have hx : ConvexMeasureConeNs2 Z (h_step_hyp_55514.Y Z) := h_step_hyp_55514.fix Z IsConvexMeasureExistsPred82
  have h_step_hyp_16150 : ConvexMeasureConeNs14 (h_step_hyp_55514.Y Z) := convex_measure_eq_lem_3976 (h_step_hyp_55514.mean Z IsConvexMeasureExistsPred82)
  have hy : ConvexMeasureConeNs2 X' (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := (closed_abs_eq_lem_2 X').1.smul θ _ (convex_measure_eq_lem_6708 hX'.1)
  have hz : ConvexMeasureConeNs2 X' (h_step_hyp_50368.Y X') := h_step_hyp_50368.fix X' hX'
  have h_card_hyp_180 : ConvexMeasureConeNs14 (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ h_step_hyp_50368.Y X') :=
    convex_measure_eq_lem_3976 (by rw [convex_measure_eq_lem_5090]; exact convex_measure_eq_zero_lem_760 θ id h_step_hyp_50368.toConvexMeasureNs1988 X' hX')
  rw [core_arithmetic_eq_lem_23318 hI h_step_hyp_16150 hx hy hz, convex_measure_eq_lem_5090,
    convex_measure_eq_lem_982 hI.symm (fun _ _ e => e) h_card_hyp_180 ((closed_abs_eq_lem_2 X').1.box _ hy _ hz) hx]
  exact CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) hx

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
