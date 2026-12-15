import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart29
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs656 : Prop where
  supp_mem_lem_6 : IdealSuppSchemeStruct6.{u}
  prop_fld_780 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → idealIdealDef_62 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      idealIdealSchemeDef_24 π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', SchemesCurvesNs172 C' (↑(idealIdealSchemeDef_24 π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  prop_fld_424 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.injDef L f).scheme),
      idealIdealDef_62 (I.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) y =
        idealIdealDef_62 I ((pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)).base y)
  prop_fld_1864 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → idealIdealDef_62 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      idealIdealSchemeDef_24 π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (idealIdealSchemeDef_24 π Z).support → idealIdealDef_62 J' x' ≤ (c : ℕ∞)
  prop_fld_1248 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.injDef L f).CoreArithmeticModelNs →
    ∀ M N : T.scheme.IdealSheafData,
      SchemesCurvesNs874 T.boundary T.ideal M N →
      SchemesCurvesNs874 (T.injDef L f).boundary (T.injDef L f).ideal
        (M.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
        (N.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
  prop_fld_970 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
    ∀ M N : T.scheme.IdealSheafData,
      SchemesCurvesNs874 T.boundary T.ideal M N →
      SchemesCurvesNs874 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal
        (M.comap h) (N.comap h)
  prop_fld_1374 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∃ M N : T.scheme.IdealSheafData, SchemesCurvesNs874 T.boundary T.ideal M N
  prop_fld_678 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      SchemesCurvesNs874 T.boundary T.ideal M N →
      SchemesCurvesNs874 T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  val_fld_1358 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', SchemesCurvesNs172 C' (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (idealIdealSchemeDef_24 π Z).support ∧
        SchemesCurvesNs172 C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  val_fld_4510 : SchemesCurvesNs584.{u}

end SchemesCurvesNs936

end
