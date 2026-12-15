module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma schemes_curves_ne_zero_lem_130 :
    HomogeneousLocalization.Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) 1 (X 1)
      (by simpa using mvpoly_poly_mem_lem_104 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem schemes_curves_eq_lem_1572 : IsSchemesCurvesNeZeroPred2 := by
  intro _ _ h
  apply schemes_curves_ne_zero_lem_130
  unfold schemesCurvesDef_108 at h
  have h1 := ((Scheme.germToFunctionField_injective mvpolyPolySchemeDef_2 (coreArithmeticDef_2152 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X 0) (mvpoly_poly_mem_lem_104 0) one_pos).inv.hom h1
  simpa using h2

end Arithmetic2.V.SchemeSetting
