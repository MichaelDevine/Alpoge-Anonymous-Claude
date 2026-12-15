import Proofs.SchemesCurves.ParshinSchemesCurvesEqPart3
import Proofs.AbelianHeights.AbelianHeightsNs112Mono
import Proofs.ArtinGalois.MatrixLinearNs28ArtinGaloisEventually
import Proofs.WittSubspace.AbelianHeightsNs112SumMem
import Proofs.WittSubspace.AbelianHeightsNs112FinPlaceFinrank
import Proofs.MatrixLinear.AbelianHeightsNs112NormLe688
import Proofs.SchemesCurves.AbelianHeightsNs112SchemesCurvesEq
import Proofs.MatrixLinear.AbelianHeightsNs112SubmoduleMatrixAbs

namespace Arithmetic2.Parshin

open WittSubspaceNs2 WittSubspaceNs958

theorem schemes_curves_eq_lem_2592 : AbelianHeightsNs112.IsMatrixLinearLePred128 := AbelianHeightsNs112.matrix_linear_eq_lem_10048 matrix_linear_eq_lem_7804 (CoreArithmeticNs3662.Variants.done CoreArithmeticNs3662.disjointDef).2.2.1

theorem schemes_curves_eq_lem_412 : AbelianHeightsNs112.IsMatrixLinearExistsPred40 :=
  have v := schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804
  have t := Loc.core_arithmetic_eq_lem_14920 matrix_linear_eq_lem_7804 (CoreArithmeticNs12.done matrix_linear_eq_lem_7804) v
  AbelianHeightsNs112.IsSumEqZeroPred6 matrix_linear_eq_lem_7804 (CoreArithmeticNs3662.Variants.done CoreArithmeticNs3662.disjointDef).2.2.1 v prime_abs_eq_lem schemes_curves_eq_lem_1492 schemes_curves_eq_lem_3588 (Loc.done t).2.1
    schemes_curves_eq_lem_2592 (AbelianHeightsNs112.matrix_linear_eq_lem_8932 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem) (AbelianHeightsNs112.index t)

theorem schemes_curves_prop_of_scheme_lem_234 (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40) (p : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g)
    (s : ConvexMeasureNs34.IsArtinGaloisIffPred110) : IsMvpolyPolyFinrankExistsPred102 ∧ IsLinIndepMatrixMatrixEqZeroPred :=
  have g := core_arithmetic_eq_lem_136 k w
  AbelianHeightsNs112.core_arithmetic_eq_lem_5110 g.place (WittSubspaceLawsNs2.SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower)
    (WittSubspaceLawsNs2.ArtinGaloisNs2360 g.scheme_eq_lem_210 g.place) (matrix_linear_ne_zero_lem_578 k w) p schemes_curves_eq_lem_412 (AbelianHeightsNs112.matrix_log_inj_exists_lem g) (AbelianHeightsNs112.schemes_curves_eq_lem_2760 k g.polynomial_rings_mem_of_has_deriv_deriv_lem s)
    (AbelianHeightsNs112.mvpolyPolySubmoduleDef g schemes_curves_eq_lem_3588)

end Arithmetic2.Parshin
