import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_506 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.IsSchemesCurvesLtPred14 := by
  intro i hi
  exact S.idealSchemeDef_8.schemes_curves_subset_lem i hi

private theorem schemes_curves_le_of_scheme_lem_78 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    ∀ i, i ≤ S.mvpolyPolySuppDef → AlgebraicGeometry.Smooth (S.schemesCurvesDef_80 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.idealSchemeDef_48 := S.val_fld_348
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_660, SchemesCurvesNs174.schemes_curves_eq_lem_120]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.mvpolyPolySuppDef := hn
      have h_le_hyp_5208 : AlgebraicGeometry.Smooth (S.schemesCurvesDef_470.schemesCurvesDef_52 n ≫ S.idealSchemeDef_48) :=
        ih (Nat.le_of_lt hlt)
      have h_step_hyp_29334 : SchemesCurvesBaseNs2 (S.schemesCurvesDef_470.schemesCurvesDef_52 n ≫ S.idealSchemeDef_48) (S.schemesCurvesDef_470.center n)
          (S.idealSchemeDef_8.boundary n) := S.idealSchemeDef_8.schemes_curves_subset_lem n hlt
      have hb : SchemesCurvesNs742 (S.schemesCurvesDef_470.schemesCurvesDef_78 n) (S.schemesCurvesDef_470.center n) :=
        S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hlt
      have hres := schemes_curves_prop_lem_546 h_step_hyp_29334 hb
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_660, SchemesCurvesNs174.schemes_curves_eq_lem_3602, Category.assoc]
      exact hres

private theorem schemes_curves_prop_of_scheme_lem_562 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.IsSchemesCurvesLePred50 := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.schemesCurvesDef_80 0) :=
        schemes_curves_le_of_scheme_lem_78 S 0 (Nat.zero_le _)
      have h0 : S.boundary_2 0 = ([] : List (S.artinGaloisDef_40 0).IdealSheafData) := by
        rw [SchemesCurvesNs374.schemes_curves_eq_lem_2884, SchemesCurvesNs226.boundary_zero]
        rfl
      rw [h0]
      exact ideal_prop_of_scheme_lem_2 (S.schemesCurvesDef_80 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.mvpolyPolySuppDef := hn
      have : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (n + 1)) :=
        schemes_curves_prop_of_scheme_lem_296 S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (n + 1)) := inferInstance
      have hE : SchemesCurvesNs108 (S.schemesCurvesDef_470.schemesCurvesDef_52 n ≫ S.idealSchemeDef_48)
          (S.idealSchemeDef_8.boundary n) := ih (Nat.le_of_lt hlt)
      have h_step_hyp_29334 : SchemesCurvesBaseNs2 (S.schemesCurvesDef_470.schemesCurvesDef_52 n ≫ S.idealSchemeDef_48) (S.schemesCurvesDef_470.center n)
          (S.idealSchemeDef_8.boundary n) := S.idealSchemeDef_8.schemes_curves_subset_lem n hlt
      have hb : SchemesCurvesNs742 (S.schemesCurvesDef_470.schemesCurvesDef_78 n) (S.schemesCurvesDef_470.center n) :=
        S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hlt
      have hres := schemes_curves_prop_of_ideal_scheme_lem_112
        (S.schemesCurvesDef_470.schemesCurvesDef_52 n ≫ S.idealSchemeDef_48) (S.schemesCurvesDef_470.schemesCurvesDef_78 n)
        (S.schemesCurvesDef_470.center n) (S.idealSchemeDef_8.boundary n) hb hE h_step_hyp_29334
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_660, SchemesCurvesNs174.schemes_curves_eq_lem_3602, Category.assoc,
        SchemesCurvesNs374.schemes_curves_eq_lem_2884, S.idealSchemeDef_8.prop_fld_34 n hlt]
      exact hres

theorem schemes_curves_prop_lem_924 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred100 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemes_curves_prop_of_scheme_lem_506 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)

theorem schemes_curves_prop_lem_258 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred42 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemes_curves_le_of_scheme_lem_78 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)

theorem schemes_curves_prop_lem_364 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred90 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemes_curves_prop_of_scheme_lem_562 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)

end SchemesCurvesNs936

end
