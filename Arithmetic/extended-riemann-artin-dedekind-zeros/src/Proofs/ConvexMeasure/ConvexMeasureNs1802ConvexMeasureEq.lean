module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1802

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_of_matrix_det_lem {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (g : convexMeasureDef_312)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hgy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => g • y v) R hgy).matrixLinearDef_38.convex_measure_eq_lem_120 p = g • (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  exact ConvexMeasureNs2026.convex_measure_prop_lem_110 (w.A.act.hom g) (w.A.prop_fld_1460 g Unit) (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy)
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end ArtinDedekindLSeries.ConvexMeasureNs1802
