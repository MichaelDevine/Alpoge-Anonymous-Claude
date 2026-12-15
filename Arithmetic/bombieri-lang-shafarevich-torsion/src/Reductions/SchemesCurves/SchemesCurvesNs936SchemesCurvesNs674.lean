import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs674 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  schemes_curves_subset_lem_8 : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  schemes_curves_subset_lem : SchemesCurvesBaseNs2 p center E
  val_fld_4044 : IsIdealSchemeIdealIffPred I center
  obj : Scheme.{u}
  map : obj ⟶ X
  prop_fld_1030 : SchemesCurvesNs742 map center
  ideal_fld : obj.IdealSheafData
  val_fld_5006 : idealIdealSchemeDef_24 map center * ideal_fld = I.comap map

namespace SchemesCurvesNs674

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def schemesCurvesDef_52 (s : SchemesCurvesNs674 p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem ideal_eq_lem_264 (s : SchemesCurvesNs674 p I E) : s.schemesCurvesDef_52 = s.map ≫ p := rfl

def mvpoly_poly_tot_deg_ne_zero_lem_28 (s : SchemesCurvesNs674 p I E) : s.obj.IdealSheafData :=
  idealIdealSchemeDef_24 s.map s.center

theorem ideal_eq_lem_180 (s : SchemesCurvesNs674 p I E) : s.mvpoly_poly_tot_deg_ne_zero_lem_28 = s.center.comap s.map := rfl

def boundary_2 (s : SchemesCurvesNs674 p I E) : List s.obj.IdealSheafData :=
  E.map (idealIdealSchemeDef_4 s.map s.center) ++ [s.mvpoly_poly_tot_deg_ne_zero_lem_28]

theorem mvpoly_poly_eq_lem_306 (s : SchemesCurvesNs674 p I E) :
    s.boundary_2 = E.map (idealIdealSchemeDef_4 s.map s.center) ++ [s.mvpoly_poly_tot_deg_ne_zero_lem_28] := rfl

theorem schemes_curves_prop_lem_1358 (s : SchemesCurvesNs674 p I E) :
    IsIdealSchemePropPred14 s.map s.center I s.ideal_fld := s.val_fld_5006

end SchemesCurvesNs674

structure SchemesCurvesNs226 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends SchemesCurvesNs174 X where
  ideal : ∀ i : ℕ, (toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData
  boundary : ∀ i : ℕ, List (toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 : ideal 0 = I.comap (toSchemesCurvesNs174.schemesCurvesDef_52 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toSchemesCurvesNs174.schemesCurvesDef_52 0))
  schemes_curves_subset_lem_8 : ∀ i, i < toSchemesCurvesNs174.length →
    AlgebraicGeometry.Smooth
      ((toSchemesCurvesNs174.center i).subschemeι ≫ toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p)
  schemes_curves_subset_lem : ∀ i, i < toSchemesCurvesNs174.length →
    SchemesCurvesBaseNs2 (toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p) (toSchemesCurvesNs174.center i) (boundary i)
  val_fld_4044 : ∀ i, i < toSchemesCurvesNs174.length →
    IsIdealSchemeIdealIffPred (ideal i) (toSchemesCurvesNs174.center i)
  prop_fld_1732 : ∀ i, i < toSchemesCurvesNs174.length →
    idealIdealSchemeDef_24 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i) * ideal (i + 1) =
      (ideal i).comap (toSchemesCurvesNs174.schemesCurvesDef_78 i)
  prop_fld_34 : ∀ i, i < toSchemesCurvesNs174.length →
    boundary (i + 1) =
      (boundary i).map (idealIdealSchemeDef_4 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i)) ++
        [idealIdealSchemeDef_24 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i)]

namespace SchemesCurvesNs226

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def schemesCurvesDef_434 (s : SchemesCurvesNs226 p I E) (i : ℕ) :
    s.toSchemesCurvesNs174.IsAbsEqPred4 i ⟶ Spec (CommRingCat.of k) :=
  s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p

theorem schemes_curves_eq_lem_3626 (s : SchemesCurvesNs226 p I E) (i : ℕ) :
    s.schemesCurvesDef_434 i = s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p := rfl

theorem schemes_curves_prop_lem_246 (s : SchemesCurvesNs226 p I E) (i : ℕ) (h : i < s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.Smooth ((s.toSchemesCurvesNs174.center i).subschemeι ≫ s.schemesCurvesDef_434 i) :=
  s.schemes_curves_subset_lem_8 i h

theorem schemes_curves_prop_lem_1456 (s : SchemesCurvesNs226 p I E) (i : ℕ) (h : i < s.toSchemesCurvesNs174.length) :
    SchemesCurvesBaseNs2 (s.schemesCurvesDef_434 i) (s.toSchemesCurvesNs174.center i) (s.boundary i) :=
  s.schemes_curves_subset_lem i h

def mvpoly_poly_tot_deg_ne_zero_lem_28 (s : SchemesCurvesNs226 p I E) (i : ℕ) : (s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)).IdealSheafData :=
  idealIdealSchemeDef_24 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i)

theorem ideal_eq_lem_180 (s : SchemesCurvesNs226 p I E) (i : ℕ) :
    s.mvpoly_poly_tot_deg_ne_zero_lem_28 i = (s.toSchemesCurvesNs174.center i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) := rfl

theorem schemes_curves_prop_lem_878 (s : SchemesCurvesNs226 p I E) (i : ℕ)
    (h : i < s.toSchemesCurvesNs174.length) :
    IsIdealSchemePropPred14 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.prop_fld_1732 i h

theorem schemes_curves_eq_lem_3014 (s : SchemesCurvesNs226 p I E) (i : ℕ) (h : i < s.toSchemesCurvesNs174.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (idealIdealSchemeDef_4 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i)) ++
        [s.mvpoly_poly_tot_deg_ne_zero_lem_28 i] :=
  s.prop_fld_34 i h

def idealDef_48 (s : SchemesCurvesNs226 p I E) :
    (s.toSchemesCurvesNs174.IsAbsEqPred4 s.toSchemesCurvesNs174.length).IdealSheafData :=
  s.ideal s.toSchemesCurvesNs174.length

theorem schemes_curves_eq_lem_1822 (s : SchemesCurvesNs226 p I E) :
    s.idealDef_48 = s.ideal s.toSchemesCurvesNs174.length := rfl

def idealDef_282 (s : SchemesCurvesNs226 p I E) :
    List (s.toSchemesCurvesNs174.IsAbsEqPred4 s.toSchemesCurvesNs174.length).IdealSheafData :=
  s.boundary s.toSchemesCurvesNs174.length

theorem schemes_curves_eq_lem_3106 (s : SchemesCurvesNs226 p I E) :
    s.idealDef_282 = s.boundary s.toSchemesCurvesNs174.length := rfl

def IsSchemesCurvesIffPred30 (s : SchemesCurvesNs226 p I E) : Prop := s.idealDef_48 = ⊤

theorem schemes_curves_iff_lem_168 (s : SchemesCurvesNs226 p I E) : s.IsSchemesCurvesIffPred30 ↔ s.idealDef_48 = ⊤ := Iff.rfl

end SchemesCurvesNs226

end SchemesCurvesNs936
