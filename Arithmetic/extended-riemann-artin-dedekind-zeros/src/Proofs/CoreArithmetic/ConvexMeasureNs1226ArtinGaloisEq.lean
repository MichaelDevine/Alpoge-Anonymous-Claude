module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.MatrixLinear.TopConeAbsEq1118Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}

theorem artin_galois_eq_zero_lem_1006 (h : Indep Z Z') {x u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hu : ConvexMeasureConeNs2 Z' u) :
    tensorLiouvilleDef_126 x u = 0 := by
  have := ConvexMeasureNs878.convex_measure_eq_lem_3396 h hN hx ((closed_abs_eq_lem_2 Z').1.zero) hu
  rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at this

theorem core_arithmetic_eq_lem_23318 (h : Indep Z Z') {x y z : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y)
    (hz : ConvexMeasureConeNs2 Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := artin_galois_eq_zero_lem_1006 h hN hx hz
  have hxy := artin_galois_eq_zero_lem_1006 h hN hx hy
  have h_eq_hyp_5050 := artin_galois_eq_zero_lem_1006 h hN hx ((closed_abs_eq_lem_2 Z').1.box _ hz _ hy)
  have hzxy : tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z y := by
    rw [convex_measure_eq_lem_500, ConvexMeasureNs878.convex_measure_eq_lem_3396 h hN hx hy hz, convex_measure_eq_lem_500]
  rw [convex_measure_eq_lem_5090 (x ⊞₂ y) z, Top.matrix_linear_eq_lem_12270 (by rw [hzxy, convex_measure_eq_lem_500 z x, hxz, zero_add])
    (by rw [h_eq_hyp_5050, hxz, hxy, add_zero]), convex_measure_eq_lem_5090 z y]

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
