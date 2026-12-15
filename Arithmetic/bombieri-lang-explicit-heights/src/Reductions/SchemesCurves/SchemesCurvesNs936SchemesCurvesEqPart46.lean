import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_lem_2512 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : injDef (schemesCurvesDef_584 k n) K ≅ schemeDef_222 K n,
      e.hom ≫ schemesCurvesDef_584 K n = schemeDef_236 (schemesCurvesDef_584 k n) K := by
  have h1 : IsPullback (schemeDef_130 (schemesCurvesDef_584 k n) K)
      (schemeDef_236 (schemesCurvesDef_584 k n) K) (schemesCurvesDef_584 k n)
      (schemesCurvesDef_136 k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (schemesCurvesDef_136 k K))
      (schemesCurvesDef_584 K n) (schemesCurvesDef_584 k n) (schemesCurvesDef_136 k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (schemesCurvesDef_136 k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def schemesCurvesDef_522 (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    injDef (schemesCurvesDef_584 k n) K ≅ schemeDef_222 K n :=
  (schemes_curves_eq_lem_2512 k K n).choose

@[simp]
theorem schemes_curves_eq_lem_2080 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (schemesCurvesDef_522 k K n).hom ≫ schemesCurvesDef_584 K n =
      schemeDef_236 (schemesCurvesDef_584 k n) K :=
  (schemes_curves_eq_lem_2512 k K n).choose_spec

theorem schemes_curves_eq_of_scheme_lem_724 (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (schemesCurvesDef_522 k K n).hom ≫ schemesCurvesDef_584 K n ≫ g =
      schemeDef_236 (schemesCurvesDef_584 k n) K ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_2080]

private theorem schemes_curves_prop_of_scheme_lem_298
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (det_exists_lem_30 : SchemesCurvesNs420
      (Scheme.Hom.ker ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_440 K)))
    (h_step_hyp_60544 : SchemesCurvesNs108
      (schemeDef_236 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_48 K) []) :
    ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544).schemeDef_56 =
      injDef (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))) K :=
  rfl

def schemeDef_128
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (det_exists_lem_30 : SchemesCurvesNs420
      (Scheme.Hom.ker ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_440 K)))
    (h_step_hyp_60544 : SchemesCurvesNs108
      (schemeDef_236 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_48 K) []) :
    ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544).schemeDef_56 ≅
      schemeDef_222 K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)) :=
  eqToIso (schemes_curves_prop_of_scheme_lem_298 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k K Y polynomial_rings_eq_lem_6492 det_exists_lem_30 h_step_hyp_60544) ≪≫
    schemesCurvesDef_522 k K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))

private theorem schemes_curves_prop_of_scheme_lem_624
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (det_exists_lem_30 : SchemesCurvesNs420
      (Scheme.Hom.ker ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_440 K)))
    (h_step_hyp_60544 : SchemesCurvesNs108
      (schemeDef_236 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_48 K) []) :
    (schemeDef_128 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k K Y polynomial_rings_eq_lem_6492 det_exists_lem_30 h_step_hyp_60544).hom ≫
        schemesCurvesDef_584 K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)) =
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544).idealSchemeDef_48 := by
  have h2 : (schemesCurvesDef_522 k K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))).hom ≫
      schemesCurvesDef_584 K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)) =
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544).idealSchemeDef_48 :=
    schemes_curves_eq_lem_2080 k K _
  have h3 : (𝟙 (injDef (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))) K) ≫
        (schemesCurvesDef_522 k K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))).hom) ≫
      schemesCurvesDef_584 K (ULift.{u, 0} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)) =
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544).idealSchemeDef_48 := by
    rw [Category.id_comp]
    exact h2
  exact h3

def schemeDef_12
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (det_exists_lem_30 : SchemesCurvesNs420
      (Scheme.Hom.ker ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_440 K)))
    (h_step_hyp_60544 : SchemesCurvesNs108
      (schemeDef_236 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_48 K) []) :
    SchemesCurvesNs562
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544) :=
  schemeDef_272 polynomial_rings_eq_of_mvpoly_poly_lem_560
    ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_232 K det_exists_lem_30 h_step_hyp_60544)
    (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose
    (schemeDef_128 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k K Y polynomial_rings_eq_lem_6492 det_exists_lem_30 h_step_hyp_60544)
    (schemes_curves_prop_of_scheme_lem_624 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k K Y polynomial_rings_eq_lem_6492 det_exists_lem_30 h_step_hyp_60544)

end SchemesCurvesNs936

end
