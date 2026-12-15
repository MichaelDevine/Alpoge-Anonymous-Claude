import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs470 (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  scheme_fld_32 : Scheme.{u}
  scheme_fld_8 : Scheme.{u}
  IsPrimeCoeffLtPred : scheme_fld_32 ⟶ T.scheme
  schemesCurvesDef_52 : scheme_fld_32 ⟶ Spec (CommRingCat.of T.base)
  ideal : scheme_fld_32.IdealSheafData
  mult : ℕ
  boundary : List scheme_fld_32.IdealSheafData
  left : scheme_fld_8 ⟶ scheme_fld_32
  top : scheme_fld_8 ⟶ Y
  prop_fld_1664 : IsPrimeCoeffLtPred ≫ T.schemesCurvesDef_52 = schemesCurvesDef_52
  dim_le : schemeSchemeDef_8 scheme_fld_32 ≤ T.dim
  isPullback : IsPullback left top IsPrimeCoeffLtPred g
  valid : (SchemesCurvesNs932.mk T.base scheme_fld_32 schemesCurvesDef_52 ideal mult boundary).CoreArithmeticModelNs

namespace SchemesCurvesNs470

variable {T : SchemesCurvesNs932.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev idealDef (S : SchemesCurvesNs470 T g) : SchemesCurvesNs932.{u} :=
  SchemesCurvesNs932.mk T.base S.scheme_fld_32 S.schemesCurvesDef_52 S.ideal S.mult S.boundary

abbrev idealDef_120 (S : SchemesCurvesNs470 T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.scheme_fld_8.IdealSheafData) :
    SchemesCurvesNs932.{u} :=
  (S.idealDef.schemeDef_92 S.scheme_fld_8 k' (S.top ≫ q) S.left).idealDef_138 E

theorem schemes_curves_eq_of_ideal_lem_208 (S : SchemesCurvesNs470 T g) (hT : T.CoreArithmeticModelNs)
    (hg : IsIdealSchemeSchemeEqPred T g) (A : S.scheme_fld_32.IdealSheafData) (y : ↥S.scheme_fld_8) :
    idealIdealDef_62 (A.comap S.left) y = idealIdealDef_62 A (S.left.base y) := by
  have zmodDef_48 :
      (SchemesCurvesNs932.mk T.base S.scheme_fld_32 S.schemesCurvesDef_52 S.ideal T.mult S.boundary).CoreArithmeticModelNs :=
    { charZero := S.valid.charZero
      val_fld_6262 := S.valid.val_fld_6262
      val_fld_2740 := S.valid.val_fld_2740
      one_le_mult := hT.one_le_mult
      quasiCompact := S.valid.quasiCompact
      smooth := S.valid.smooth
      val_fld_1686 := S.valid.val_fld_1686 }
  exact hg S.scheme_fld_32 S.IsPrimeCoeffLtPred S.schemesCurvesDef_52 S.ideal S.boundary zmodDef_48 S.prop_fld_1664
    S.scheme_fld_8 S.left S.top S.isPullback A y

theorem schemes_curves_le_of_ideal_lem_154 (S : SchemesCurvesNs470 T g) (hT : T.CoreArithmeticModelNs)
    (hg : IsIdealSchemeSchemeEqPred T g) (A : S.scheme_fld_32.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.scheme_fld_32, idealIdealDef_62 A x ≤ c) (y : ↥S.scheme_fld_8) :
    idealIdealDef_62 (A.comap S.left) y ≤ c := by
  rw [S.schemes_curves_eq_of_ideal_lem_208 hT hg A y]
  exact hA (S.left.base y)

theorem schemes_curves_prop_lem_1266 (S : SchemesCurvesNs470 T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end SchemesCurvesNs470

def IsSchemePropPred20 (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : SchemesCurvesNs470 T g) (E : List S.scheme_fld_8.IdealSheafData),
    SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.idealDef_120 k' q E).CoreArithmeticModelNs →
      IsIdealIdealExistsPred6 E (S.ideal.comap S.left)
        = (IsIdealIdealExistsPred6 S.boundary S.ideal).comap S.left

def IsSchemePropPred28 (F : SchemesCurvesNs54.{u}) (n : ℕ) (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : SchemesCurvesNs470 T g),
    (∀ x : ↥S.scheme_fld_32, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.scheme_fld_8.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.idealDef_120 k' q E).CoreArithmeticModelNs →
      schemeSchemeDef_8 S.scheme_fld_8 ≤ n →
        SchemesCurvesNs566 S.left (F (S.idealDef_120 k' q E)).toSchemesCurvesNs174 (F S.idealDef).toSchemesCurvesNs174

def IsSchemePropPred16 (τ : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : SchemesCurvesNs470 T g),
    SchemesCurvesNs122.SchemesCurvesNs50 S.idealDef →
    ∀ (E : List S.scheme_fld_8.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap S.left) S.boundary) E →
      SchemesCurvesNs122.SchemesCurvesNs50 (S.idealDef_120 k' q E) →
        SchemesCurvesNs566 S.left
          (schemesCurvesDef_546 τ (S.idealDef_120 k' q E)).toSchemesCurvesNs174
          (schemesCurvesDef_546 τ S.idealDef).toSchemesCurvesNs174

structure SchemeStruct62 (τ : IdealSchemeStruct56.{u}) (F : SchemesCurvesNs54.{u}) (n : ℕ)
    (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : IsSchemePropPred28 F n T g k' q
  flat : AlgebraicGeometry.Flat g
  val_fld_2688 : IsSchemePropPred16 τ T g k' q
  val_fld_6288 : IsSchemePropPred20 T g k' q
  order : IsIdealSchemeSchemeEqPred T g

end SchemesCurvesNs936

end
