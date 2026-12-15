import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves650
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SuppStruct10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart15
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1204
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs158

private theorem schemes_curves_prop_lem_384 (hG : SchemesCurvesNs656.{u}) :
    IsIdealSchemeEqPred6.{u} := by
  intro T hT L _ _ f B b pB h_step_hyp_24618 MatrixLinearNs1146 EB h_step_hyp_44922 Q a b' hpb A y
  subst h_step_hyp_24618
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) b
      (Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.schemesCurvesDef_52) (schemesCurvesDef_646 T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.schemesCurvesDef_52) (schemesCurvesDef_646 T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.schemesCurvesDef_52) (schemesCurvesDef_646 T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : idealIdealDef_62 (A.comap a) y
      = idealIdealDef_62 (A.comap (Limits.pullback.fst (b ≫ T.schemesCurvesDef_52) (schemesCurvesDef_646 T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_1114 E.hom _ y
  have h2 := hG.prop_fld_424
    (SchemesCurvesNs932.mk T.base B (b ≫ T.schemesCurvesDef_52) MatrixLinearNs1146 T.mult EB) h_step_hyp_44922 L f A (E.hom.base y)
  have h3 : idealIdealDef_62 A
      ((Limits.pullback.fst (b ≫ T.schemesCurvesDef_52) (schemesCurvesDef_646 T.base L f)).base (E.hom.base y))
      = idealIdealDef_62 A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem schemes_curves_prop_lem_804 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) : SuppStruct10 hinv := by
  have h := schemes_curves_prop_lem_358 hG.val_fld_4510 hinv
      (schemes_curves_prop_lem_384 hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      schemes_curves_prop_of_ideal_scheme_lem_80 := fun T hTm => h.schemes_curves_prop_of_ideal_scheme_lem_80 T hTm trivial
      val_fld_4784 := fun T hTm hc => h.val_fld_4784 T hTm trivial hc }

theorem schemes_curves_le_lem_150 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) (n : ℕ)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) (fun T => schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)) A := by
  have h_step_hyp_18768 : SuppStruct10 hinv := schemes_curves_prop_lem_804 hG hinv
  refine
    { cert := fun T hT hdim i hi => schemes_curves_prop_lem_1100 hG hinv h_step_hyp_18768 hspec hT hdim i hi
      prop_fld_30 := fun T hT hdim hE h_step_hyp_30152 =>
        schemes_curves_prop_lem_714 hG hinv h_step_hyp_18768 hspec hT hdim hE h_step_hyp_30152
      center_nonempty := fun T hT hdim i hi =>
        supp_nonempty_lem hG hinv h_step_hyp_18768 hspec hT hdim i hi
      schemes_curves_prop_of_ideal_scheme_lem_80 := fun T hT hdim => schemes_curves_prop_lem_490 hG hinv h_step_hyp_18768 hspec hT hdim
      val_fld_4784 := fun T hT hdim hc =>
        schemes_curves_eq_zero_lem_34 hinv T A hc
      base_change := ?_
      val_fld_6256 := ?_
      val_fld_6136 := ?_
      val_fld_3690 := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' h_le_hyp_68
    exact schemes_curves_prop_of_ideal_scheme_lem_468 hG hinv n A B hspec T hT hdim L
      (schemesCurvesDef_44 T L f) (schemesCurvesDef_650 T L f) E' hE.symm hT' h_le_hyp_68
      (schemes_curves_prop_lem_640 hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' h_le_hyp_68
    have hp := schemes_curves_prop_of_ideal_scheme_lem_468 hG hinv n A B hspec T hT hdim L
      (schemesCurvesDef_44 T L f) (schemesCurvesDef_650 T L f) E' hE.symm hT' h_le_hyp_68
      (schemes_curves_prop_lem_640 hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (schemesCurvesDef_650 T L f) :=
      h_step_hyp_40808 T.base L f T.scheme T.schemesCurvesDef_52
    exact hp.schemes_curves_prop_of_surj_scheme_lem_10 fun i hi =>
      (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mp
        (supp_nonempty_lem hG hinv h_step_hyp_18768 hspec hT hdim i hi)
  · intro T hT hdim Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' hE hT' h_le_hyp_68
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact schemes_curves_prop_of_ideal_scheme_lem_468 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_le_hyp_68 (schemes_curves_prop_of_scheme_lem_758 hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hsurj hq E' hE hT' h_le_hyp_68
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    have := hsurj
    have hp := schemes_curves_prop_of_ideal_scheme_lem_468 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_le_hyp_68 (schemes_curves_prop_of_scheme_lem_758 hG hinv n A B hspec T hT hdim h q hq)
    exact hp.schemes_curves_prop_of_surj_scheme_lem_10 fun i hi =>
      (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mp
        (supp_nonempty_lem hG hinv h_step_hyp_18768 hspec hT hdim i hi)

theorem schemes_curves_le_lem_122 (hG : SchemesCurvesNs656.{u})
    (hres : SchemesCurvesNs810.{u}) (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  schemes_curves_le_lem_150 hG schemes_curves_prop_lem_244 n A B hspec

end SchemesCurvesNs158

end SchemesCurvesNs936

end
