import Proofs.AbelianHeights.AbelianHeightsStateNsMatrixDetEq
import Proofs.PolynomialRings.AbelianHeightsStateNsCoreArithmeticEq
import Proofs.WittSubspace.AbelianHeightsStateNsPolynomialRingsEq
import Proofs.PolynomialRings.AbelianHeightsStateNsExtend2
import Proofs.WittSubspace.AbelianHeightsStateNsCoeffNeZero
import Proofs.AbelianHeights.AbelianHeightsStateNsTransportSplit
import Proofs.MatrixLinear.AbelianHeightsStateNsCardExists46
import Proofs.MatrixLinear.AbelianHeightsStateNsInjMatrixDet
import Proofs.PolynomialRings.AbelianHeightsStateNsPolynomialRingsNs984
import Proofs.CoreArithmetic.AbelianHeightsStateNsCombinatoricsGraphEq
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticEqPart6
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticEqPart8
import Proofs.PolynomialRings.AbelianHeightsStateNsWittSubspace864
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticEqPart7
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticEqPart5
import Proofs.AbelianHeights.AbelianHeightsStateNsDiscrAbsLePart2
import Proofs.CoreArithmetic.AbelianHeightsStateNsComputableEq818
import Proofs.AbelianHeights.AbelianHeightsStateNsAbelianHeights638
import Proofs.WittSubspace.AbelianHeightsStateNsDiscrAbsLe
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticEqPart4
import Proofs.MatrixLinear.AbelianHeightsStateNsMatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsStateNsDiscrAbsLe
import Proofs.CoreArithmetic.PolynomialRingsNs106CoreArithmeticEqPart11

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open V V.PolynomialRingsNs106

theorem schemes_curves_prop_lem_20 : ExplicitInequalities := fun combinatoricsGraphDef_72 𝒟 e B C h =>
  combinatorics_graph_eq_lem_5220 core_arithmetic_eq_lem_23484 (core_arithmetic_eq_lem_6658 (core_arithmetic_eq_lem_19070 core_arithmetic_eq_lem_5504)) combinatoricsGraphDef_72 𝒟 e B C
    (core_arithmetic_eq_lem_17548 core_arithmetic_eq_lem_3742 witt_subspace_eq_zero_lem_12 deriv_eq_lem_842 coeff_eq_lem_310 abelian_heights_eq_lem_862 matrix_linear_eq_lem_10752
      (combinatorics_graph_eq_lem_2296 polynomial_rings_eq_lem_7080 polynomial_rings_eq_lem_4212) combinatoricsGraphDef_72 𝒟 e B C h)

theorem core_arithmetic_eq_lem_18964 : IsWittSubspaceExistsPred122 :=
  witt_subspace_prop_lem_714 mvpoly_poly_mem_lem_136 witt_subspace_eq_lem_176 core_arithmetic_eq_lem_24480 matrix_linear_eq_lem_9432 abelian_heights_eq_lem_476
    (witt_subspace_eq_lem_240 mvpoly_poly_ideal_eq_lem_2 exit) abelian_heights_eq_lem_272 witt_subspace_eq_lem_1648

theorem ncard_eq_lem (h : IsLogHeightDiscrFinrankExistsPred12 Set.univ fun C L => C * (1 + L)) : Uniform2 :=
  core_arithmetic_prop_lem_1362 schemes_curves_prop_lem_20 core_arithmetic_eq_lem_18964 h

theorem core_arithmetic_eq_lem_20108 (h : ∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C) : MatrixLinearNs1664 :=
  core_arithmetic_prop_lem_1570 schemes_curves_prop_lem_20 core_arithmetic_eq_lem_18964 h

theorem core_arithmetic_eq_lem_226 (h : WittSubspaceNs424.IsComputableExistsPred134) : PolynomialRingsNs966 :=
  core_arithmetic_eq_lem_15276 schemes_curves_prop_lem_20 abelian_heights_eq_lem_114 core_arithmetic_eq_lem_4654 h

theorem core_arithmetic_prop_lem_3558 {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsMvpolyPolyFinrankNeZeroPred2 True Set.univ e (fun n _ => B n) C) :
    AllDegreesForm :=
  witt_subspace_prop_lem_52 schemes_curves_prop_lem_20 h

end Arithmetic2.AbelianHeightsStateNs
