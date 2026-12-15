module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_9460 (w : CombinatoricsGraphNs232 L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) := by
  classical
  let s : convexMeasureDef_696 w.D q' → convexMeasureDef_696 w.D q := fun x => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
  let e : convexMeasureDef_696 w.D q' × (κ → convexMeasureDef_696 w.D q) ≃ convexMeasureDef_696 w.D q' × (κ → convexMeasureDef_696 w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
