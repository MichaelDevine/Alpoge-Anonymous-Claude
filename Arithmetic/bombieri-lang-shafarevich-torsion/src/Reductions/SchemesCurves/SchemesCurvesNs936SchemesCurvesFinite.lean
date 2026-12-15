import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart40
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_finite_of_scheme_lem_6 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemesCurvesDef_136 k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem schemes_curves_prop_of_scheme_lem_688 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (schemeDef_236 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemesCurvesDef_136 k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem schemes_curves_prop_of_scheme_lem_350 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (schemeDef_236 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemesCurvesDef_136 k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure SchemesCurvesNs736 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  schemeDef_56 : Scheme.{u}
  idealSchemeDef_48 : schemeDef_56 ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ schemeDef_56
  val_fld_3576 : AlgebraicGeometry.IsAffine schemeDef_56
  val_fld_2460 : AlgebraicGeometry.Smooth idealSchemeDef_48
  val_fld_3324 : AlgebraicGeometry.LocallyOfFiniteType idealSchemeDef_48
  val_fld_5944 : AlgebraicGeometry.QuasiCompact idealSchemeDef_48
  closed_fld : AlgebraicGeometry.IsClosedImmersion emb
  val_fld_4150 : SchemesCurvesNs420 emb.ker
  comp_eq : emb ≫ idealSchemeDef_48 = p
  val_fld_760 : SchemesCurvesNs108 idealSchemeDef_48 ([] : List schemeDef_56.IdealSheafData)

namespace SchemesCurvesNs736

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance h_step_hyp_51368 (D : SchemesCurvesNs736 k Y p) :
    AlgebraicGeometry.IsAffine D.schemeDef_56 := D.val_fld_3576

instance h_step_hyp_20074 (D : SchemesCurvesNs736 k Y p) :
    AlgebraicGeometry.Smooth D.idealSchemeDef_48 := D.val_fld_2460

instance h_step_hyp_56962 (D : SchemesCurvesNs736 k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.idealSchemeDef_48 :=
  D.val_fld_3324

instance h_step_hyp_40292 (D : SchemesCurvesNs736 k Y p) :
    AlgebraicGeometry.QuasiCompact D.idealSchemeDef_48 := D.val_fld_5944

instance h_step_hyp_7342 (D : SchemesCurvesNs736 k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.closed_fld

end SchemesCurvesNs736

def idealClosedDef_2 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (det_exists_lem_30 : SchemesCurvesNs420 e.ker) (hcomp : e ≫ q = p)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A.IdealSheafData)) :
    SchemesCurvesNs736 k Y p where
  schemeDef_56 := A
  idealSchemeDef_48 := q
  emb := e
  val_fld_3576 := inferInstance
  val_fld_2460 := inferInstance
  val_fld_3324 := inferInstance
  val_fld_5944 := inferInstance
  closed_fld := inferInstance
  val_fld_4150 := det_exists_lem_30
  comp_eq := hcomp
  val_fld_760 := h_step_hyp_59650

namespace SchemesCurvesNs736

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem schemes_curves_eq_lem_2900 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (schemeDef_130 p K ≫ D.emb) ≫ D.idealSchemeDef_48 =
      schemeDef_236 p K ≫ schemesCurvesDef_136 k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def schemesCurvesDef_440 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K] [Algebra k K] :
    injDef p K ⟶ injDef D.idealSchemeDef_48 K :=
  pullback.lift (schemeDef_130 p K ≫ D.emb) (schemeDef_236 p K)
    (schemes_curves_eq_lem_2900 D K)

@[simp]
theorem schemes_curves_eq_lem_3176 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.schemesCurvesDef_440 K ≫ schemeDef_130 D.idealSchemeDef_48 K = schemeDef_130 p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem schemes_curves_eq_lem_1938 (D : SchemesCurvesNs736 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.schemesCurvesDef_440 K ≫ schemeDef_236 D.idealSchemeDef_48 K = schemeDef_236 p K :=
  pullback.lift_snd _ _ _

theorem schemes_curves_prop_lem_852 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.schemesCurvesDef_440 K) (schemeDef_130 p K) (schemeDef_130 D.idealSchemeDef_48 K)
      D.emb := by
  have h_eq_hyp_6070 : IsPullback (D.schemesCurvesDef_440 K ≫ schemeDef_236 D.idealSchemeDef_48 K)
      (schemeDef_130 p K) (schemesCurvesDef_136 k K) (D.emb ≫ D.idealSchemeDef_48) := by
    rw [schemes_curves_eq_lem_1938 D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (schemesCurvesDef_136 k K)).flip
  exact IsPullback.of_right h_eq_hyp_6070 (schemes_curves_eq_lem_3176 D K)
    (IsPullback.of_hasPullback D.idealSchemeDef_48 (schemesCurvesDef_136 k K)).flip

theorem closed_prop_lem_42 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.schemesCurvesDef_440 K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (schemes_curves_prop_lem_852 D K).flip D.closed_fld

instance h_step_hyp_30018 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.schemesCurvesDef_440 K) :=
  closed_prop_lem_42 D K

theorem schemes_curves_prop_lem_742 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (injDef D.idealSchemeDef_48 K) :=
  schemes_curves_prop_lem_76 D.idealSchemeDef_48 K

theorem schemes_curves_prop_lem_816 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (schemeDef_236 D.idealSchemeDef_48 K) :=
  schemes_curves_prop_of_scheme_lem_350 D.idealSchemeDef_48 K

theorem schemes_curves_finite_lem_30 (D : SchemesCurvesNs736 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 D.idealSchemeDef_48 K) :=
  schemes_curves_finite_of_scheme_lem_6 D.idealSchemeDef_48 K

theorem schemes_curves_prop_lem_56 (D : SchemesCurvesNs736 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (schemeDef_236 D.idealSchemeDef_48 K) :=
  schemes_curves_prop_of_scheme_lem_688 D.idealSchemeDef_48 K

def idealDef_232 (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (det_exists_lem_30 : SchemesCurvesNs420 (D.schemesCurvesDef_440 K).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 (schemeDef_236 D.idealSchemeDef_48 K)
      ([] : List (injDef D.idealSchemeDef_48 K).IdealSheafData)) :
    SchemesCurvesNs736 K (injDef p K) (schemeDef_236 p K) where
  schemeDef_56 := injDef D.idealSchemeDef_48 K
  idealSchemeDef_48 := schemeDef_236 D.idealSchemeDef_48 K
  emb := D.schemesCurvesDef_440 K
  val_fld_3576 := schemes_curves_prop_lem_742 D K
  val_fld_2460 := schemes_curves_prop_lem_816 D K
  val_fld_3324 := schemes_curves_finite_lem_30 D K
  val_fld_5944 := schemes_curves_prop_lem_56 D K
  closed_fld := closed_prop_lem_42 D K
  val_fld_4150 := det_exists_lem_30
  comp_eq := schemes_curves_eq_lem_1938 D K
  val_fld_760 := h_step_hyp_59650

end SchemesCurvesNs736

abbrev SchemesCurvesNs868 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], SchemesCurvesNs736 k Y p → SchemesCurvesNs174 Y

abbrev SchemeStruct86 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], SchemesCurvesNs736 k Y p

def SchemesCurvesNs868.schemesCurvesDef_410 (R : SchemesCurvesNs868.{u}) (S : SchemeStruct86.{u}) :
    SchemesCurvesNs402.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem SchemesCurvesNs868.schemes_curves_eq_of_scheme_lem_980 (R : SchemesCurvesNs868.{u}) (S : SchemeStruct86.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.schemesCurvesDef_410 S k Y p = R k Y p (S k Y p) := rfl

def SchemesCurvesNs868.SchemeStruct26 (R : SchemesCurvesNs868.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : SchemesCurvesNs736 k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def SchemesCurvesNs868.SchemeStruct2 (R : SchemesCurvesNs868.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : SchemesCurvesNs736 k Y p) (D' : SchemesCurvesNs736 k Y' p')
    (φ : D'.schemeDef_56 ⟶ D.schemeDef_56) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.idealSchemeDef_48 = D'.idealSchemeDef_48 →
    IsPullback D'.emb ψ φ D.emb →
    SchemesCurvesNs566 ψ (R k Y' p' D') (R k Y p D)

def SchemesCurvesNs868.SchemeStruct76 (R : SchemesCurvesNs868.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (injDef p K)]
    (det_exists_lem_30 : SchemesCurvesNs420 (D.schemesCurvesDef_440 K).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 (schemeDef_236 D.idealSchemeDef_48 K)
      ([] : List (injDef D.idealSchemeDef_48 K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (injDef p K) := schemes_curves_prop_lem_76 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 p K) :=
      schemes_curves_finite_of_scheme_lem_6 p K
    haveI : AlgebraicGeometry.QuasiCompact (schemeDef_236 p K) :=
      schemes_curves_prop_of_scheme_lem_688 p K
    SchemesCurvesNs138 (schemeDef_130 p K)
      (R K (injDef p K) (schemeDef_236 p K) (D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650))
      (R k Y p D)

end SchemesCurvesNs936

end
