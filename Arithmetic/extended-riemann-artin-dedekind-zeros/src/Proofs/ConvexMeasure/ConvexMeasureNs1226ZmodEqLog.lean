module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem zmod_eq_of_log_lem_4 (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (h_step_hyp_7182 : w.ConvexMeasureNs1206 sc Q (fun m μ => a m μ - θ))
    {h_step_hyp_38028 : ZmodLogZmodStruct w sc q (fun m μ => a m μ - θ)} {h_step_hyp_50368 : ZmodLogZmodStruct w sc q' (fun m μ => a m μ - θ)} (h_step_hyp_43496 : AbsZmodStruct2 h_step_hyp_38028) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_38028.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) (h_step_hyp_50368.Y X') ≤ tendstoDef sc 2 := by
  classical
  set P : towerBound → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_eq_hyp_4346.1
  have hX' : MatrixLinearNs1134 X' := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 P h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 X →
      MatrixLinearNs1134 fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ (PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) X hX)
  let y : ConvexMeasureNs1988 w (ZMod q × ZMod q') := h_step_hyp_38028.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : ConvexMeasureNs1988 w (ZMod q × ZMod q') := PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 h_step_hyp_50368.toConvexMeasureNs1988
  have hu : ConvexMeasureNs956 ((PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst y)).Y P) :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst y)).fix P h_eq_hyp_4346) hloc
  have hu' : ConvexMeasureNs956 ((PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst y')).Y P) :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst y')).fix P h_eq_hyp_4346) hloc
  have hsplit := PolynomialRingsNs52.convex_measure_eq_of_inj_lem_46 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_eq_hyp_4346 hI (x := 0) (x' := h_step_hyp_50368.Y X')
    (PolynomialRingsNs52.convex_measure_eq_lem_4236 _) (h_step_hyp_50368.fix X' hX') PolynomialRingsNs52.convex_measure_eq_zero_lem_180 (h_step_hyp_50368.mean X' hX')
    (by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438]; rfl)
  have hR : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_50368.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') = h_step_hyp_50368.Y X' := hsplit
  rw [← hR]
  have hc := ConvexMeasureNs1482.zmod_le_of_log_lem_4 hq hQ h_step_hyp_55370 hT h_step_hyp_7182 h_step_hyp_43496 h_step_hyp_28466 h_eq_hyp_4346
  calc _ ≤ dist (h_step_hyp_38028.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂
          (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
        (h_step_hyp_50368.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') :=
        convex_measure_le_lem_2350 hu hu' 1
    _ ≤ dist (h_step_hyp_38028.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
        (h_step_hyp_50368.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _
    _ ≤ tendstoDef sc 2 := by simpa only [one_smul] using hc

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
