import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme32
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs470

variable {T : SchemesCurvesNs932.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem schemes_curves_prop_lem_1204 (S : SchemesCurvesNs470 T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem schemes_curves_eq_lem_1864 (S : SchemesCurvesNs470 T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.schemesCurvesDef_52 = q) :
    S.left ≫ S.schemesCurvesDef_52 = S.top ≫ q := by
  rw [← S.prop_fld_1664, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem schemes_curves_prop_of_ideal_lem_46 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (S : SchemesCurvesNs470 T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.scheme_fld_8.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.idealDef_120 k' q E).CoreArithmeticModelNs) :
    (S.idealDef.schemeDef_92 S.scheme_fld_8 k' (S.top ≫ q) S.left).CoreArithmeticModelNs :=
  h_step_hyp_854.prop_fld_1714 (S.idealDef_120 k' q E) hV
    ((S.idealDef.schemeDef_92 S.scheme_fld_8 k' (S.top ≫ q) S.left).boundary) hE.symm

theorem schemes_curves_le_lem_376 (S : SchemesCurvesNs470 T g) (hT : T.CoreArithmeticModelNs)
    (hg : IsIdealSchemeSchemeEqPred T g)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme_fld_32, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.scheme_fld_8) :
    idealIdealDef_62 (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.schemes_curves_le_of_ideal_lem_154 hT hg S.ideal _ h_step_hyp_30152 y

end SchemesCurvesNs470

theorem schemes_curves_prop_of_scheme_lem_758 (hG : SchemesCurvesNs656.{u}) (τ : IdealSchemeStruct56.{u}) (n : ℕ)
    (F h_step_hyp_10098 : SchemesCurvesNs54.{u}) (hF : SchemesCurvesNs436 (fun d => d ≤ n) F h_step_hyp_10098)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.schemesCurvesDef_52 = q) :
    SchemeStruct62 τ F n T g T.base q := by
  have h_step_hyp_54922 : IsIdealSchemeSchemeEqPred T g := schemes_curves_prop_of_scheme_lem_790 T hT g
  refine ⟨?_, ?_, ?_, ?_, h_step_hyp_54922⟩
  · intro S h_step_hyp_30152 E hE hV h_step_hyp_34806
    have : AlgebraicGeometry.Smooth S.left := SchemesCurvesNs470.schemes_curves_prop_lem_1204 S
    exact hF.val_fld_6136 S.idealDef S.valid (le_trans S.dim_le hdim) h_step_hyp_30152 S.scheme_fld_8
      (S.top ≫ q) S.left (SchemesCurvesNs470.schemes_curves_eq_lem_1864 S q hq) E hE hV h_step_hyp_34806
      (fun y => SchemesCurvesNs470.schemes_curves_le_lem_376 S hT h_step_hyp_54922 h_step_hyp_30152 y)
  · exact inferInstance
  · intro S h_step_hyp_18768 E hE h_eq_hyp_6784
    have : AlgebraicGeometry.Smooth S.left := SchemesCurvesNs470.schemes_curves_prop_lem_1204 S
    exact schemes_curves_prop_of_ideal_scheme_lem_86 hG.val_fld_4510 τ S.idealDef h_step_hyp_18768
      S.scheme_fld_8 (S.top ≫ q) S.left (SchemesCurvesNs470.schemes_curves_eq_lem_1864 S q hq) E hE h_eq_hyp_6784
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := SchemesCurvesNs470.schemes_curves_prop_lem_1204 S
    exact hG.schemes_curves_eq_of_ideal_scheme_lem_1022 S.idealDef S.valid S.scheme_fld_8
      (S.top ≫ q) S.left (SchemesCurvesNs470.schemes_curves_eq_lem_1864 S q hq)
      (SchemesCurvesNs470.schemes_curves_prop_of_ideal_lem_46 hG.val_fld_4510 S T.base q E hE hV)
      E hE hV

end SchemesCurvesNs936

end
