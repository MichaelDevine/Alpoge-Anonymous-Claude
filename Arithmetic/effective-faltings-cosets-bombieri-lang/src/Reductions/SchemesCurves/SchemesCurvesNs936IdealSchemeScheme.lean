import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IsIdealSchemeSchemeEqPred (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
    (SchemesCurvesNs932.mk T.base B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
    b ≫ T.schemesCurvesDef_52 = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      idealIdealDef_62 (A.comap q) y = idealIdealDef_62 A (q.base y)

theorem schemes_curves_prop_of_scheme_lem_790 (T : SchemesCurvesNs932.{u}) (_hT : T.CoreArithmeticModelNs)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    IsIdealSchemeSchemeEqPred T g := by
  intro B b pB MatrixLinearNs1146 EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact schemes_curves_eq_of_ideal_scheme_lem_772 T.base pB q A y

theorem schemes_curves_prop_lem_426 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (_hT : T.CoreArithmeticModelNs) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    IsIdealSchemeSchemeEqPred T (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  intro B b pB MatrixLinearNs1146 EB hB hcomm Q q p hpb A y
  have h_eq_hyp_6070 : IsPullback q (p ≫ pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) pB
      (schemesCurvesDef_646 T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  have he : h_eq_hyp_6070.isoPullback.hom ≫ pullback.fst pB (schemesCurvesDef_646 T.base L f) = q :=
    h_eq_hyp_6070.isoPullback_hom_fst
  have : IsOpenImmersion h_eq_hyp_6070.isoPullback.hom := inferInstance
  have h_eq_hyp_322 := hG.prop_fld_424 (SchemesCurvesNs932.mk T.base B pB MatrixLinearNs1146 T.mult EB) hB L f A
      (h_eq_hyp_6070.isoPullback.hom.base y)
  have hq : (pullback.fst pB (schemesCurvesDef_646 T.base L f)).base (h_eq_hyp_6070.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc idealIdealDef_62 (A.comap q) y
      = idealIdealDef_62 (A.comap (h_eq_hyp_6070.isoPullback.hom ≫
          pullback.fst pB (schemesCurvesDef_646 T.base L f))) y := by
        rw [he]
    _ = idealIdealDef_62 ((A.comap (pullback.fst pB (schemesCurvesDef_646 T.base L f))).comap
          h_eq_hyp_6070.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = idealIdealDef_62 (A.comap (pullback.fst pB (schemesCurvesDef_646 T.base L f)))
          (h_eq_hyp_6070.isoPullback.hom.base y) :=
        schemes_curves_eq_of_ideal_scheme_lem_672 _ _ y
    _ = idealIdealDef_62 A ((pullback.fst pB (schemesCurvesDef_646 T.base L f)).base
          (h_eq_hyp_6070.isoPullback.hom.base y)) := h_eq_hyp_322
    _ = idealIdealDef_62 A (q.base y) := by rw [hq]

end SchemesCurvesNs936

end
