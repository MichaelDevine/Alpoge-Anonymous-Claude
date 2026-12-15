import Proofs.CoreArithmetic.LogarithmicHeightsPolynomialRingsEq
import Proofs.MatrixLinear.ProjectiveHeightsMvpolyPolyEq
import Proofs.PolynomialRings.LogarithmicHeightsSum10
import Proofs.MatrixLinear.LogarithmicHeightsMatrixLinearMem
import Proofs.PolynomialRings.LogarithmicHeightsSchemesCurvesEq
import Proofs.PolynomialRings.LogarithmicHeightsPolynomialRings1858
import Proofs.PolynomialRings.LogarithmicHeightsCoprimeEq
import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart2
import Proofs.PolynomialRings.SearchHeightsMatrixLinearExists
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart3
import Proofs.SchemesCurves.SchemeSettingMvpolyPoly370
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEqPart2
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart4

namespace Arithmetic2.LogarithmicHeights

open V.SchemeSetting

theorem matrix_linear_prop_lem_2180 (h : ConvexMeasureNs564 fun n => 2 ^ 2 ^ (n + 12)) : General ∧ WittSubspaceNs904 ∧ Hyperbolic := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := matrix_linear_eq_lem_3818 matrix_linear_eq_lem_9578
  obtain ⟨field, point, hyp⟩ := polynomial_rings_eq_lem_4394 ProjectiveHeights.matrix_linear_ne_zero_lem_126 (le_refl 16)
    (polynomial_rings_eq_lem_2376 _ (fun _ => Nat.two_pow_pos _) h)
    (PolynomialRingsNs1830 polynomial_rings_eq_lem_482 Hyperbolic.Log2.core_arithmetic_eq_lem_15680 matrix_linear_mem_of_mvpoly_poly_lem_134)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      polynomial_rings_eq_lem_5392 matrix_linear_mem_of_mvpoly_poly_lem_134 M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (polynomial_rings_eq_lem_5392 matrix_linear_mem_of_mvpoly_poly_lem_134 M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem finrankDef : SearchHeights.AbelianHeightsStruct226 :=
  SearchHeights.core_arithmetic_eq_lem_4984 polynomial_rings_eq_lem_4126 schemes_curves_eq_lem_2386

theorem convexMeasureDef_638 : ConvexMeasureNs34 := polynomial_rings_eq_lem_1642 finrankDef

end Arithmetic2.LogarithmicHeights
