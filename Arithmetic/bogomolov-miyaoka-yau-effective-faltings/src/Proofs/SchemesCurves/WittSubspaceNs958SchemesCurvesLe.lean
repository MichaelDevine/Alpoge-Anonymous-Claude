import Proofs.CoreArithmetic.MatrixLinearNs136CoreArithmetic2590
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEq
import Proofs.AbelianHeights.SmoothCurvePolynomialRingsLe
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmetic2590
import Proofs.CoreArithmetic.MatrixLinearNs1334CoreArithmeticEq
import Proofs.WittSubspace.WittSubspaceNs958CoreArithmetic90
import Proofs.CoreArithmetic.WittSubspaceNs958MatrixLinear1292
import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

namespace Arithmetic2.Parshin.WittSubspaceNs958

open SmoothCurve

theorem schemes_curves_le_lem_2 : IsDerivSumExistsPred4 := artin_galois_eq_lem_8984 MatrixLinearNs136.schemes_curves_prop_lem_20.2.1

theorem scheme_eq_lem_200 (g : ℕ) (h : 2 ≤ g) : IsMvpolyPolyFinrankExistsPred72 g := core_arithmetic_eq_lem_7546.scheme_eq_lem_200 h

theorem scheme_eq_lem_210 : Scheme.SchemesCurvesStruct36 :=
  have a := core_arithmetic_prop_lem_216.core_arithmetic_eq_lem_136 (core_arithmetic_prop_lem_2590.before core_arithmetic_eq_lem_15968)
  have b := AbelianHeightsStateNs.core_arithmetic_eq_lem_1570 submodulePrimeDef_10 a MilnorWood.MatrixLinearNs110.WittSubspaceNs592
  have s := AbelianHeightsStateNs.core_arithmetic_prop_lem_2590
  ⟨a.words', a.mvpoly_poly_eq_zero_lem_70, a.sections', a.val_fld_3126, a.val_fld_3560, a.val_fld_5968, b.val_fld_248, b.val_fld_1014,
    submodulePrimeDef_10.val_fld_4976 a b.IsMvpolyPolyAbsEventuallyPred, b.powers, b.val_fld_2046, a.val_fld_3932, a.val_fld_1666, a.val_fld_2674,
    a.val_fld_4960, a.val_fld_6092, s.val_fld_5678 b, s.val_fld_1628 b, s.val_fld_1268 b (s.val_fld_2458 b), s.val_fld_5304 b⟩

theorem convexMeasureDef_638 : CoreArithmeticStruct334 ∧ AbelianHeightsStateNs.WittSubspaceStruct26 ∧ AbelianHeightsStateNs.ConvexMeasureNs60 ∧ AbelianHeightsStateNs.MatrixLinearNs724 ∧ AbelianHeightsStateNs.IsIdealPrimeExistsPred :=
  have a := core_arithmetic_prop_lem_2590.before core_arithmetic_eq_lem_15968
  have b := AbelianHeightsStateNs.core_arithmetic_eq_lem_1570 submodulePrimeDef_10 (core_arithmetic_prop_lem_216.core_arithmetic_eq_lem_136 a) MilnorWood.MatrixLinearNs110.WittSubspaceNs592
  have s := AbelianHeightsStateNs.core_arithmetic_prop_lem_2590
  ⟨a, s.val_fld_2458 b, s.val_fld_5678 b, s.val_fld_1628 b, s.val_fld_2166 b⟩

theorem change : SchemesCurvesStruct40 := core_arithmetic_eq_lem_21906

end Arithmetic2.Parshin.WittSubspaceNs958
