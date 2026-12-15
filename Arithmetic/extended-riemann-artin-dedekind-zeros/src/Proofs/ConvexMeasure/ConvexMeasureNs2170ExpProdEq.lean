module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.ConvexMeasureNs1698ConvexMeasure486

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem exp_prod_eq_of_disjoint_lem {N : ℕ} {J : Fin N → Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.ConvexMeasureReductionNs2 (u i)) (hR : ∀ i, ConvexMeasureExactNs (u i) R)
    (hw : ∀ i a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(core_arithmetic_prop_lem_1546 Finset.univ u).schemes_curves_eq_lem_2 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2 := by
  have h := (ConvexMeasureNs1698.exp_integral_prop_of_disjoint_lem matrix_eq_zero_lem_168 hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170
