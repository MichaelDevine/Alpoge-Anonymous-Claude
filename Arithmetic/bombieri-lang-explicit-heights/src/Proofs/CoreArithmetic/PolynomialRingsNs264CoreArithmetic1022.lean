import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticExists
import Proofs.CombinatoricsGraph.PolynomialRingsNs264SumProdEq
import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEq
import Proofs.WittSubspace.PolynomialRingsNs264WittSubspaceMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs264PolynomialRingsLt
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe
import Proofs.PolynomialRings.PolynomialRingsNs264WittSubspaceMvpoly
import Proofs.AbelianHeights.PolynomialRingsNs264LogHeightLe
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsEq
import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEqPart3
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsMvpoly
import Proofs.CoreArithmetic.PolynomialRingsNs264ComputableEq100

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264

open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 AbcStatement

theorem core_arithmetic_prop_lem_1022 (combinatorics_graph_eq_lem_5172 : HeightTransfer.IsPolynomialRingsEqPred992) (transfer : HeightTransfer.IsPolynomialRingsEqPred126)
    (sections : Lang.ArtinGaloisNs442) (linear_recurrence_eq_lem_118 : IsComputableEqPred2)
    (witt_subspace_eq_lem_1532 : IsComputableEqPred30) : IsWittSubspaceEqPred4 :=
  (core_arithmetic_exists_of_log_surj_lem combinatorics_graph_eq_lem_5172 transfer sections linear_recurrence_eq_lem_118 combinatorics_graph_eq_lem_6170 witt_subspace_eq_lem_1654 polynomial_rings_lt_lem_84 abelian_heights_eq_lem_2846
    polynomial_rings_eq_lem_3266 abelian_heights_eq_lem_2736 abelian_heights_eq_lem_3084).1 witt_subspace_eq_lem_1532

theorem core_arithmetic_prop_lem_1570 (combinatorics_graph_eq_lem_5172 : HeightTransfer.IsPolynomialRingsEqPred992) (transfer : HeightTransfer.IsPolynomialRingsEqPred126)
    (sections : Lang.ArtinGaloisNs442) (linear_recurrence_eq_lem_118 : IsComputableEqPred2)
    (witt_subspace_eq_lem_1532 : IsComputableEqPred54) : MatrixLinearNs1664 :=
  (core_arithmetic_exists_of_log_surj_lem combinatorics_graph_eq_lem_5172 transfer sections linear_recurrence_eq_lem_118 combinatorics_graph_eq_lem_6170 witt_subspace_eq_lem_1654 polynomial_rings_lt_lem_84 abelian_heights_eq_lem_2846
    polynomial_rings_eq_lem_3266 abelian_heights_eq_lem_2736 abelian_heights_eq_lem_3084).2 witt_subspace_eq_lem_1532

theorem core_arithmetic_eq_lem_14194 (h : IsWittSubspaceEqPred4) : IsAbelianHeightsExistsPred188 ∧ IsLogHeightFinrankExistsPred22 :=
  ⟨(core_arithmetic_eq_lem_22130 core_arithmetic_eq_lem_2054 coreArithmeticDef_2072).1 h.2.1, (core_arithmetic_eq_lem_22130 core_arithmetic_eq_lem_2054 coreArithmeticDef_2072).2.2 h.2.2.1⟩

theorem witt_subspace_prop_lem_710 (good : CoreArithmeticNs3170 mvpolyPolyDef_176) (h : MatrixLinearNs1664) : IsAbelianHeightsExistsPred258 :=
  (core_arithmetic_eq_lem_22130 core_arithmetic_eq_lem_2054 mvpolyPolyDef_176).2.1 good h.2.1

theorem core_arithmetic_prop_lem_656 (named : AbelianHeightsStateNs.ExplicitInequalities) (bound : AbelianHeightsStateNs.AbelianHeightsNs578)
    (h : WittSubspaceNs424.PolynomialRingsNs780 abelianHeightsDef_636 fun g d => abelianHeightsDef_636 (g + d)) : IsComputableEqPred48 :=
  ⟨computable_eq_lem_594, computable_eq_lem_684, abelian_heights_prop_lem_526 core_arithmetic_eq_lem_8856 named bound h⟩

end Arithmetic2.PolynomialRingsNs264
