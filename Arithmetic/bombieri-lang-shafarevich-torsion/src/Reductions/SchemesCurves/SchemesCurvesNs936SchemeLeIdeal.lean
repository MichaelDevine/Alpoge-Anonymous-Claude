import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem scheme_le_of_ideal_lem_8 {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev schemesCurvesDef_770 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' SchemesCurvesNs936.IsIdealAbsIdealIffPred2 T.ideal T.mult}

abbrev schemesCurvesDef_664 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (schemesCurvesDef_770 T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨schemesCurvesDef_770 T j hj, h⟩

theorem schemes_curves_le_lem_206 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem schemes_curves_prop_lem_1582 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.ArtinGaloisNs56) :
    IsIdealSchemePropPred2 (s.schemesCurvesDef_454 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩) :=
    ((schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).1 hV.val_fld_1686).1 _ hmem
  rw [SchemesCurvesNs590.schemes_curves_eq_lem_614]
  exact SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_352 T.schemesCurvesDef_52 s.toSchemesCurvesNs174.isoZero _ hD

theorem scheme_eq_lem_102 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (schemesCurvesDef_770 T j hj)) :
    idealDef_124 T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((schemesCurvesDef_664 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  abs_scheme_subset_lem T j hj h

theorem schemes_curves_eq_lem_1702 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (schemesCurvesDef_770 T j hj)) :
    idealDef_124 T j hj = ⊤ :=
  schemes_curves_eq_of_abs_lem_2 T j hj h

theorem supp_subset_lem_18 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((idealDef_124 T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (schemesCurvesDef_770 T j hj)
  · rw [scheme_eq_lem_102 T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (scheme_le_of_ideal_lem_8 (T.boundary.get ⟨j, hj⟩) (schemesCurvesDef_664 T j hj h).ι))
  · rw [schemes_curves_eq_lem_1702 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def IsSuppSchemeLtPred2 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (schemesCurvesDef_770 T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((schemesCurvesDef_664 T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      schemesCurvesDef_770 T j hj

theorem supp_prop_lem_2 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : IsSuppSchemeLtPred2 T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((idealDef_124 T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (schemesCurvesDef_770 T j hj)
  · rw [scheme_eq_lem_102 T j hj h, hc h]
    exact h
  · rw [schemes_curves_eq_lem_1702 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end SchemesCurvesNs70

end SchemesCurvesNs936

end
