import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq254
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart19
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs538
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_closed_scheme_lem_66
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : SchemesCurvesNs430 S) (s' : SchemesCurvesNs430 S')
    (hs : s.IsSuppSchemeLtPred) (hs' : s'.IsSuppSchemeLtPred)
    (hpb : SchemesCurvesNs138 h' s'.schemesCurvesDef_28 s.schemesCurvesDef_28) :
    SchemesCurvesNs138 h (closedSuppDef ι' s' hres hno hs').schemesCurvesDef_28
      (closedSuppDef ι s hres hno hs).schemesCurvesDef_28 := by
  have hstrict : SchemesCurvesNs138 h
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)
      ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) :=
    schemes_curves_prop_of_scheme_lem_712 ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) h
  have hN : ∀ i : ℕ, i ≤ ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).length →
      AlgebraicGeometry.IsLocallyNoetherian (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).IsAbsEqPred4 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).IsAbsEqPred4 i) :=
      schemes_curves_prop_of_closed_supp_lem_2 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).IsAbsEqPred4 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).IsAbsEqPred4 i) :=
      schemes_curves_prop_of_scheme_lem_856
        (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) i hi
    infer_instance
  have h_step_hyp_8244 : SchemesCurvesNs960 ι' s'.schemesCurvesDef_28
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) :=
    SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_70 ι ι' h h' hsq s.schemesCurvesDef_28
      ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) s'.schemesCurvesDef_28
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) hN hN'
      (schemes_curves_prop_of_closed_supp_lem_4 ι s hres hno hs) hpb hstrict
  have hequiv : ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)).SchemesCurvesNs26
      ((closedSuppDef ι' s' hres hno hs').schemesCurvesDef_28) :=
    SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_32 ι' h_step_hyp_8244
      (schemes_curves_prop_of_closed_supp_lem_4 ι' s' hres hno hs')
  exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_502 hstrict hequiv

theorem schemes_curves_prop_of_closed_scheme_lem_22
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : SchemesCurvesNs430 S) (s' : SchemesCurvesNs430 S')
    (hs : s.IsSuppSchemeLtPred) (hs' : s'.IsSuppSchemeLtPred)
    (hpb : SchemesCurvesNs566 h' s'.schemesCurvesDef_28 s.schemesCurvesDef_28) :
    SchemesCurvesNs566 h (closedSuppDef ι' s' hres hno hs').schemesCurvesDef_28
      (closedSuppDef ι s hres hno hs).schemesCurvesDef_28 := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have h_step_hyp_57922 : SchemesCurvesNs138 h' (s.schemesCurvesDef_28.schemeDef_66 h') s.schemesCurvesDef_28 :=
    schemes_curves_prop_of_scheme_lem_712 s.schemesCurvesDef_28 h'
  have hstrict : SchemesCurvesNs138 h
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)
      ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) :=
    schemes_curves_prop_of_scheme_lem_712 ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) h
  have hN : ∀ i : ℕ, i ≤ ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).length →
      AlgebraicGeometry.IsLocallyNoetherian (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).IsAbsEqPred4 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).IsAbsEqPred4 i) :=
      schemes_curves_prop_of_closed_supp_lem_2 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).IsAbsEqPred4 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h).IsAbsEqPred4 i) :=
      schemes_curves_prop_of_scheme_lem_856
        (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) i hi
    infer_instance
  have h_step_hyp_8244 : SchemesCurvesNs960 ι' (s.schemesCurvesDef_28.schemeDef_66 h')
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) :=
    SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_70 ι ι' h h' hsq s.schemesCurvesDef_28
      ((closedSuppDef ι s hres hno hs).schemesCurvesDef_28) (s.schemesCurvesDef_28.schemeDef_66 h')
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) hN hN'
      (schemes_curves_prop_of_closed_supp_lem_4 ι s hres hno hs) h_step_hyp_57922 hstrict
  have h_step_hyp_40774 : SchemesCurvesNs960 ι' (s.schemesCurvesDef_28.schemeDef_66 h').schemesCurvesDef_272
      ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)).schemesCurvesDef_272 :=
    schemes_curves_prop_of_closed_scheme_lem_62 ι' (s.schemesCurvesDef_28.schemeDef_66 h')
      (((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h) hN' h_step_hyp_8244
  have heq : ((s.schemesCurvesDef_28.schemeDef_66 h').schemesCurvesDef_272).SchemesCurvesNs26 s'.schemesCurvesDef_28 :=
    SchemesCurvesNs566.absDef_28 h_step_hyp_57922.schemes_curves_prop_of_scheme_lem_422 hpb
  have h_step_hyp_4988 : SchemesCurvesNs960 ι' s'.schemesCurvesDef_28
      ((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)).schemesCurvesDef_272 :=
    SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_16 ι' heq h_step_hyp_40774
  have h_step_hyp_62158 : (((((closedSuppDef ι s hres hno hs).schemesCurvesDef_28).schemeDef_66 h)).schemesCurvesDef_272).SchemesCurvesNs26
      ((closedSuppDef ι' s' hres hno hs').schemesCurvesDef_28) :=
    SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_32 ι' h_step_hyp_4988
      (schemes_curves_prop_of_closed_supp_lem_4 ι' s' hres hno hs')
  exact SchemesCurvesNs566.core_arithmetic_prop_lem_14 hstrict.schemes_curves_prop_of_scheme_lem_422 h_step_hyp_62158

end SchemesCurvesNs936
