module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMovePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs2076

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_eq_of_matrix_det_lem_34 {A : MatrixLinearNs110} {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : convexMeasureDef_312) (p : ℚ × ℚ) :
    g • ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _).matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 =
      ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _).matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 := by
  have hz : ∀ v, (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _).z v =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 (A.act.hom g) (A.prop_fld_1460 g Unit)
        ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _).z v) := fun v => by
    show ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • x v) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 (A.act.hom g) (A.prop_fld_1460 g Unit) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (x v))
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact (ConvexMeasureNs534.artin_galois_prop_lem_1504 (A.act.hom g) (A.prop_fld_1460 g Unit) R (x v)).symm
  rw [ConvexMeasureNs2026.convex_measure_prop_lem_110 (A.act.hom g) (A.prop_fld_1460 g Unit)
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _)
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • x v)) R fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) rfl hz p,
    ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs118.convex_measure_eq_lem_3866]
  rfl

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs2076
