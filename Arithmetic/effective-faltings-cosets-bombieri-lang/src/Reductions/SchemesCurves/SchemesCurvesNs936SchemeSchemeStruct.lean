import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart46
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemeSchemeStruct where
  IsCoreArithmeticExistsPred526 : SchemeStruct86.{u}
  val_exists_of_deriv_coeff_lem : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], SchemesCurvesNs562 (IsCoreArithmeticExistsPred526 k Y p)
  scheme_fld_24 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (det_exists_lem_30 : SchemesCurvesNs420 (Scheme.Hom.ker ((IsCoreArithmeticExistsPred526 k Y p).schemesCurvesDef_440 K)))
    (h_step_hyp_59650 : SchemesCurvesNs108 (schemeDef_236 (IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K) []),
    SchemesCurvesNs562 ((IsCoreArithmeticExistsPred526 k Y p).idealDef_232 K det_exists_lem_30 h_step_hyp_59650)

theorem schemes_curves_prop_of_scheme_lem_78 (R : SchemesCurvesNs868.{u})
    (C : SchemeSchemeStruct.{u}) (hinv : R.SchemeStruct84)
    (h_step_hyp_18522 : R.SchemeStruct76)
    (h_step_hyp_59650 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q []) :
    SchemeStruct76 (R.schemesCurvesDef_410 C.IsCoreArithmeticExistsPred526) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have h_finite_hyp_222 : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 p K) :=
    schemes_curves_finite_of_scheme_lem_6 p K
  have h_step_hyp_24208 : AlgebraicGeometry.QuasiCompact (schemeDef_236 p K) :=
    schemes_curves_prop_of_scheme_lem_688 p K
  have h_step_hyp_60544 : SchemesCurvesNs108
      (schemeDef_236 (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K)
      ([] : List (injDef (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K).IdealSheafData) :=
    h_step_hyp_59650 K (injDef (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K)
      (schemeDef_236 (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K)
      (SchemesCurvesNs736.schemes_curves_prop_lem_816 (C.IsCoreArithmeticExistsPred526 k Y p) K)
  have hsq : IsPullback (schemeDef_130 p K) ((C.IsCoreArithmeticExistsPred526 k Y p).schemesCurvesDef_440 K)
      (C.IsCoreArithmeticExistsPred526 k Y p).emb (schemeDef_130 (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K) :=
    (SchemesCurvesNs736.schemes_curves_prop_lem_852 (C.IsCoreArithmeticExistsPred526 k Y p) K).flip
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemeDef_130 (C.IsCoreArithmeticExistsPred526 k Y p).idealSchemeDef_48 K) :=
    inferInstance
  have h_step_hyp_12186 : AlgebraicGeometry.QuasiCompact (C.IsCoreArithmeticExistsPred526 k Y p).emb := inferInstance
  have h_step_hyp_58196 : AlgebraicGeometry.QuasiCompact ((C.IsCoreArithmeticExistsPred526 k Y p).schemesCurvesDef_440 K) :=
    schemes_curves_prop_of_scheme_lem_746 hsq
  have h_step_hyp_17940 : SchemesCurvesNs420 (Scheme.Hom.ker ((C.IsCoreArithmeticExistsPred526 k Y p).schemesCurvesDef_440 K)) := by
    rw [schemes_curves_eq_of_scheme_lem_1090 hsq]
    exact SchemesCurvesNs420.schemes_curves_prop_of_ideal_scheme_lem_542 (C.IsCoreArithmeticExistsPred526 k Y p).val_fld_4150 _
  exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_502 (h_step_hyp_18522 k Y p (C.IsCoreArithmeticExistsPred526 k Y p) K h_step_hyp_17940 h_step_hyp_60544)
    (hinv K (injDef p K) (schemeDef_236 p K)
      ((C.IsCoreArithmeticExistsPred526 k Y p).idealDef_232 K h_step_hyp_17940 h_step_hyp_60544)
      (C.IsCoreArithmeticExistsPred526 K (injDef p K) (schemeDef_236 p K))
      (C.scheme_fld_24 k Y p K h_step_hyp_17940 h_step_hyp_60544)
      (C.val_exists_of_deriv_coeff_lem K (injDef p K) (schemeDef_236 p K)))

def schemesCurvesDef_852 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_31298 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    SchemeSchemeStruct.{u} where
  IsCoreArithmeticExistsPred526 := schemesCurvesDef_234 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560
  val_exists_of_deriv_coeff_lem := fun k _ _ Y p _ _ _ _ => schemeDef_250 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y p
  scheme_fld_24 := fun k _ _ Y p _ _ _ _ K _ _ _ det_exists_lem_30 h_step_hyp_60544 =>
    schemeDef_12 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 k K Y p det_exists_lem_30 h_step_hyp_60544

@[simp]
theorem schemes_curves_eq_lem_890 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_31298 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    (schemesCurvesDef_852 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560).IsCoreArithmeticExistsPred526 = schemesCurvesDef_234 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 :=
  rfl

end SchemesCurvesNs936

end
