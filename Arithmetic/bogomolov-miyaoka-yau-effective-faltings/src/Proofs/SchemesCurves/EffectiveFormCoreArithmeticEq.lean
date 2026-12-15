import Proofs.SchemesCurves.EffectiveFormWittSubspaceNs1034
import Proofs.SchemesCurves.ParshinSchemesCurvesEqPart3

namespace Arithmetic2.EffectiveForm
open Parshin WittSubspaceNs958

theorem core_arithmetic_eq_lem_15082 : CoreArithmeticNs14 :=
  ⟨matrix_linear_eq_lem_7804, (CoreArithmeticNs3662.Variants.done CoreArithmeticNs3662.disjointDef).2.2.1, schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804, WittSubspaceNs2.prime_abs_eq_lem, schemes_curves_eq_lem_1492, schemes_curves_eq_lem_3588⟩

theorem WittSubspaceNs1034.core_arithmetic_eq_lem_226 (h : WittSubspaceNs1034) (t : PolynomialRingsNs54) (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40)
    (s : ConvexMeasureNs34.IsArtinGaloisIffPred110) (f : ValAbsStruct2) (v : MatrixLinearNs1334.LinIndepProdStruct) (p : IsMvpolyPolyFinrankExistsPred86) (G : ℕ → ℕ) (c : Computable G) (r : coreArithmeticDef_90 G) :
    PolynomialRingsNs966 ∧ IsIdealNormIdealDiscrExistsPred2 ∧ IsIdealNormIdealDiscrExistsPred4 :=
  have d := h.matrixLinearDef_14 core_arithmetic_eq_lem_15082 (h.coreArithmeticDef_18 t core_arithmetic_eq_lem_15082 (ArtinGaloisNs214.ArtinGaloisNs52.done matrix_linear_eq_lem_7804.val_fld_1726 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem matrix_linear_eq_lem_7804.val_fld_880))
    (Loc.core_arithmetic_eq_lem_14920 matrix_linear_eq_lem_7804 (CoreArithmeticNs12.done matrix_linear_eq_lem_7804) core_arithmetic_eq_lem_15082.val) (schemes_curves_eq_lem_822 v)
  h.schemes_curves_prop_lem_482 (core_arithmetic_eq_lem_136 k w) schemes_curves_eq_lem_3588 s f p (h.abelian_heights_eq_lem_778 G c r) d.1 d.2

end Arithmetic2.EffectiveForm
