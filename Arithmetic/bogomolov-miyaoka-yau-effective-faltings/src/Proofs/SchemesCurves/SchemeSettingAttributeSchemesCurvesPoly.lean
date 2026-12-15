module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq
public import Proofs.SchemesCurves.SchemeSettingIdealLe70

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private theorem schemes_curves_prop_of_poly_lem_2 (b : Fin 2)
    (e : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem schemes_curves_prop_lem_1398 (U : mvpolyPolySchemeDef_2.affineOpens)
    [IsRegularRing Γ(mvpolyPolySchemeDef_2, U.1)] (y : mvpolyPolySchemeDef_2) (hy : y ∈ U.1) :
    IsRegularLocalRing (mvpolyPolySchemeDef_2.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := mvpolyPolySchemeDef_2.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (mvpolyPolySchemeDef_2.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem abs_eq_lem_1558 : IsArtinGaloisEqPred158 := by
  intro h y
  obtain hy | hy := ideal_le_lem_70 y
  · obtain ⟨e, -⟩ := h 0
    have := schemes_curves_prop_of_poly_lem_2 0 e
    exact schemes_curves_prop_lem_1398 (schemesCurvesDef_322 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := schemes_curves_prop_of_poly_lem_2 1 e
    exact schemes_curves_prop_lem_1398 (schemesCurvesDef_322 1) y hy

end

end Arithmetic2.V.SchemeSetting
