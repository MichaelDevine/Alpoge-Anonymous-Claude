import Proofs.CoreArithmetic.ProjectiveHeightsCoreArithmeticEqPart2
import Proofs.MatrixLinear.ProjectiveHeightsMvpolyPolyEq
import Proofs.MatrixLinear.ProjectiveHeightsArtinGalois2320
import Proofs.ArtinGalois.ProjectiveHeightsPolynomialRings22
import Proofs.PolynomialRings.ProjectiveHeightsPolynomialRings1242
import Proofs.PolynomialRings.ProjectiveHeightsPolynomialRingsNs1830
import Proofs.PolynomialRings.ProjectiveHeightsMvpolyPolySum
import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic3764
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesMemPart2
import Proofs.MatrixLinear.SchemeSettingMatrixLinear608
import Proofs.MatrixLinear.SchemeSettingIdeal58Part2
import Proofs.MatrixLinear.SchemeSettingDegExistsMvpoly
import Proofs.SchemesCurves.SchemeSettingDetSumEq
import Proofs.SchemesCurves.SchemeSettingSubmodule6
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart8
import Proofs.SchemesCurves.SchemeSettingLocalRingNatDeg6
import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic300
import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart2
import Proofs.PolynomialRings.SearchHeightsMatrixLinearEq
import Proofs.MatrixLinear.SearchHeightsMatrixLinearMem
import Proofs.PolynomialRings.SearchHeightsMatrixLinearExists
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart3

namespace Arithmetic2.ProjectiveHeights

open V.SchemeSetting SearchHeights

theorem artinGaloisDef_40 : CoreArithmeticNs172 := core_arithmetic_le_lem_4614 matrix_linear_ne_zero_lem_126 (le_refl 16)

theorem core_arithmetic_eq_lem_7734 : PolynomialRingsStruct32 :=
  matrix_linear_eq_lem_8870 polynomial_rings_eq_lem_482 schemes_curves_eq_lem_2386 matrix_linear_eq_lem_9578

theorem core_arithmetic_eq_lem_14706 : IsArtinGaloisEqPred1988 := artin_galois_eq_lem_9556 schemes_curves_eq_lem_3032
  (core_arithmetic_prop_lem_2330 matrix_linear_eq_lem_5906 matrix_linear_eq_lem_1038 matrix_linear_eq_lem_1692
    schemes_curves_eq_lem_922 submodule_mem_lem_74 core_arithmetic_eq_lem_6318) core_arithmetic_eq_lem_7734

theorem matrix_linear_prop_lem_2180 (h : Birational fun n => ack 9 (n + 1)) :
    (General ∧ WittSubspaceNs904 ∧ Hyperbolic ∧ TensorLiouvilleNs8) ∧ IsMvpolyPolyExistsPred206 fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := core_arithmetic_eq_lem_9484 matrix_linear_ne_zero_lem_126 (by norm_num : 9 ≤ 16) le_rfl
    (polynomial_rings_eq_lem_2376 _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => core_arithmetic_eq_lem_14706 M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (core_arithmetic_eq_lem_14706 M X gen)⟩,
    PolynomialRingsNs1830 core_arithmetic_eq_lem_7734 (polynomial_rings_exists_lem_698 Hyperbolic.core_arithmetic_eq_lem_15680 core_arithmetic_eq_lem_7734)
      (polynomial_rings_exists_lem_760 Hyperbolic.core_arithmetic_eq_lem_1232 core_arithmetic_eq_lem_7734) _ point,
    image (core_arithmetic_eq_lem_4984 polynomial_rings_eq_lem_4126 schemes_curves_eq_lem_2386) core_arithmetic_eq_lem_14706⟩, point⟩

theorem convexMeasureDef_638 : ∃ (M g : ℕ) (X : HeightTransfer.ConvexMeasureIncNs M), 0 < X.n ∧ M ≤ g ∧ X.PolynomialRingsNs10 g ∧ IsGeneralType ℚ X.K X.n :=
  polynomial_rings_exists_lem_632 (core_arithmetic_eq_lem_4984 polynomial_rings_eq_lem_4126 schemes_curves_eq_lem_2386) schemes_curves_eq_lem_184
    core_arithmetic_eq_lem_8498

end Arithmetic2.ProjectiveHeights
