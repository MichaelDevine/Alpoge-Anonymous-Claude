import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves166
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemesCurvesNs936

def IsIdealSchemeEqPred6 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)),
          IsPullback a b' b (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), idealIdealDef_62 (A.comap a) y = idealIdealDef_62 A (a y)

instance h_step_hyp_40808 (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (schemesCurvesDef_646 k L f)) :=
  inferInstance

private theorem schemes_curves_prop_of_ideal_lem_54 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_30152 : IsIdealSchemeEqPred6.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E')
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 ((T.injDef L f).idealDef_138 E')) :
    SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (schemesCurvesDef_546 hinv ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv T).toSchemesCurvesNs174 := by
  have : AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    inferInstance
  have h_le_hyp_14824 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)),
          IsPullback a b' b (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), idealIdealDef_62 (A.comap a) z = idealIdealDef_62 A (a z) :=
    h_step_hyp_30152 T hT.valid L f
  exact schemes_curves_prop_of_ideal_scheme_lem_20 h_step_hyp_854 hinv T
    (pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) L
    (pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
    (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) E' hT hE.symm hT' h_le_hyp_14824

theorem schemes_curves_prop_lem_358
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_30152 : IsIdealSchemeEqPred6.{u}) (P : ℕ → Prop) :
    SchemesCurvesNs122.SuppStruct8 P (schemesCurvesDef_546 hinv) := by
  have h_eq_hyp_1346 := schemes_curves_prop_lem_934 h_step_hyp_854 hinv
  have coeff_ne_zero_of_val_lem : ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i : ℕ, i < (schemesCurvesDef_546 hinv T).length →
        (schemesCurvesDef_546 hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mp
      (supp_lt_lem_2 h_step_hyp_854 hinv T hT i hi)
  refine
    { val_fld_5172 := fun T hT _ => h_eq_hyp_1346.val_fld_5172 T hT
      cert := fun T hT _ => h_eq_hyp_1346.cert T hT
      base_change := ?_
      val_fld_6256 := ?_
      center_eq := fun T hT _ => h_eq_hyp_1346.center_eq T hT
      val_fld_2388 := fun T hT _ => h_eq_hyp_1346.val_fld_2388 T hT
      matrix_linear_le_lem_318 := fun T hT _ => h_eq_hyp_1346.matrix_linear_le_lem_318 T hT
      val_fld_5886 := fun T hT _ => h_eq_hyp_1346.val_fld_5886 T hT
      center_nonempty := fun T hT _ => h_eq_hyp_1346.center_nonempty T hT
      schemes_curves_prop_of_ideal_scheme_lem_80 := fun T hT _ => h_eq_hyp_1346.schemes_curves_prop_of_ideal_scheme_lem_80 T hT
      val_fld_6136 := ?_
      val_fld_3690 := ?_
      val_fld_4784 := fun T hT _ => h_eq_hyp_1346.val_fld_4784 T hT }
  · intro T hT _ L instL h_step_hyp_38560 f E' hE hT' _
    exact schemes_curves_prop_of_ideal_lem_54 h_step_hyp_854 hinv h_step_hyp_30152 T hT L f E' hE hT'
  · intro T hT _ L instL h_step_hyp_38560 f E' hE hT' _
    exact (schemes_curves_prop_of_ideal_lem_54 h_step_hyp_854 hinv h_step_hyp_30152 T hT L f E' hE
      hT').schemes_curves_prop_of_surj_scheme_lem_10 (coeff_ne_zero_of_val_lem T hT)
  · intro T hT _ Y q h h_step_hyp_24084 hq E' hE hT' _
    exact schemes_curves_prop_of_ideal_scheme_lem_86 h_step_hyp_854 hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h h_step_hyp_24084 h_step_hyp_39620 hq E' hE hT' _
    exact (schemes_curves_prop_of_ideal_scheme_lem_86 h_step_hyp_854 hinv T hT Y q h hq E' hE
      hT').schemes_curves_prop_of_surj_scheme_lem_10 (coeff_ne_zero_of_val_lem T hT)

end SchemesCurvesNs936
