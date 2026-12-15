import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppExists
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

abbrev schemesCurvesDef_430 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    T.ArtinGaloisNs56 :=
  ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealSchemeDef_92
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138

abbrev schemesCurvesDef_122 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    T.ArtinGaloisNs56 :=
  ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealSchemeDef_92
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138

end SchemesCurvesNs70

structure SchemesCurvesStruct116 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) : Prop where
  prop_fld_2398 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme))
  scheme_eq_lem_322 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
          (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (SchemesCurvesNs70.schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).isoZero.hom
  schemes_curves_prop_lem_636 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
      (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
          (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
            (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
            (SchemesCurvesNs70.idealDef_294 T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (SchemesCurvesNs70.schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).isoZero.hom).comap
          ((SchemesCurvesNs70.schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 0)
  prop_fld_1706 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.ArtinGaloisNs56),
      IsIdealSchemePropPred2 (S.schemesCurvesDef_454 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  schemes_curves_subset_lem_14 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
          (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.IsSuppIffPred t ⊆
          ⇑(SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr t) ⁻¹'
            ((SchemesCurvesNs70.schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_342 j t)
  schemes_curves_prop_lem_932 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
      (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
          (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
            (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.IsSuppIffPred t ⊆
          ⇑(SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t) ⁻¹'
            ((SchemesCurvesNs70.schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_342 j (t + 1))
  one_le_mult : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → 1 ≤ T.mult
  prop_fld_826 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs70.idealDef_124 T j hj = ⊤ →
        (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
          (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
          (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
                T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsIdealSchemePropPred2 ((SchemesCurvesNs70.schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                (SchemesCurvesNs70.idealDef_74 T) s hpr t))
  prop_fld_2380 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
        ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
        (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
          (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
          (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
              (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
                T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsIdealSchemePropPred2 ((SchemesCurvesNs70.schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t))
  schemes_curves_eq_lem_3132 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
          (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.schemesCurvesDef_454 t =
          SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr t ≫
            (SchemesCurvesNs70.schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 t
  schemes_curves_prop_lem_266 :
    ∀ (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
      (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
      (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
      (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
          (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
            (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.schemesCurvesDef_454 t =
          SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t ≫
            (SchemesCurvesNs70.schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1)
  prop_fld_2352 :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((idealSchemeIdealDef_14 f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  prop_fld_1836 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def IsSchemesCurvesPropPred94 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ArtinGaloisNs56) : Prop :=
  ∃ (D : (t : ℕ) → (S.IsAbsEqPred4 t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, IsIdealSchemePropPred2 (S.schemesCurvesDef_454 t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.IsAbsEqPred4 t)) ⊆ ((D t).support : Set ↥(S.IsAbsEqPred4 t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.IsAbsEqPred4 0)))) ∧
      D 1 = (D 0).comap (S.schemesCurvesDef_78 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = idealIdealSchemeDef_4 (S.schemesCurvesDef_78 t) (S.center t) (D t)) ∧
    (IsIdealAbsIdealIffPred2 S.idealDef_48 T.mult ∩ ((D S.length).support : Set ↥(S.IsAbsEqPred4 S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.schemesCurvesDef_342 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 (D t).subscheme ((D t).subschemeι ≫ S.schemesCurvesDef_454 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.schemesCurvesDef_342 j t)
          ((S.center t).comap (D t).subschemeι))

private theorem schemes_curves_prop_of_ideal_supp_lem_16 {T : SchemesCurvesNs932.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ArtinGaloisNs56) (len : ℕ) (D : (t : ℕ) → (S.IsAbsEqPred4 t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, IsIdealSchemePropPred2 (S.schemesCurvesDef_454 t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.IsAbsEqPred4 t)) ⊆ ((D t).support : Set ↥(S.IsAbsEqPred4 t)))
    (h5 : ∀ t < len, D (t + 1) = idealIdealSchemeDef_4 (S.schemesCurvesDef_78 t) (S.center t) (D t))
    (core_arithmetic_eq_lem_23628 : IsIdealAbsIdealIffPred2 (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.IsAbsEqPred4 len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.schemesCurvesDef_342 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 (D t).subscheme ((D t).subschemeι ≫ S.schemesCurvesDef_454 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.schemesCurvesDef_342 j t)
          ((S.center t).comap (D t).subschemeι)) :
    IsSchemesCurvesPropPred94 T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun h_ne_zero_hyp_1932 => Bool.noConfusion h_ne_zero_hyp_1932, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822]
  exact core_arithmetic_eq_lem_23628

private theorem schemes_curves_prop_of_ideal_supp_lem_52 {T : SchemesCurvesNs932.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ArtinGaloisNs56) (len : ℕ) (hlen : S.length = len + 1)
    (CoreArithmeticNs646 : (S.IsAbsEqPred4 0).IdealSheafData) (complexAnalyticDef_62 : (t : ℕ) → (S.IsAbsEqPred4 (t + 1)).IdealSheafData)
    (h_step_hyp_62540 : IsIdealSchemePropPred2 (S.schemesCurvesDef_454 0) CoreArithmeticNs646)
    (h1b : ∀ t ≤ len, IsIdealSchemePropPred2 (S.schemesCurvesDef_454 (t + 1)) (complexAnalyticDef_62 t))
    (h2 : CoreArithmeticNs646 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.IsAbsEqPred4 0)) ⊆ (CoreArithmeticNs646.support : Set ↥(S.IsAbsEqPred4 0)))
    (h_step_hyp_14808 : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.IsAbsEqPred4 (t + 1))) ⊆
        ((complexAnalyticDef_62 t).support : Set ↥(S.IsAbsEqPred4 (t + 1))))
    (h4 : IsOpen (⇑CoreArithmeticNs646.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.IsAbsEqPred4 0))))
    (h_eq_hyp_1048 : complexAnalyticDef_62 0 = CoreArithmeticNs646.comap (S.schemesCurvesDef_78 0))
    (h5 : ∀ t < len, complexAnalyticDef_62 (t + 1) =
        idealIdealSchemeDef_4 (S.schemesCurvesDef_78 (t + 1)) (S.center (t + 1)) (complexAnalyticDef_62 t))
    (core_arithmetic_eq_lem_23628 : IsIdealAbsIdealIffPred2 (S.ideal (len + 1)) T.mult ∩
             ((complexAnalyticDef_62 len).support : Set ↥(S.IsAbsEqPred4 (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (complexAnalyticDef_62 t).subscheme.IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥(complexAnalyticDef_62 t).subscheme,
            (complexAnalyticDef_62 t).subschemeι x ∉ S.schemesCurvesDef_342 j (t + 1) →
              ∃ V : (complexAnalyticDef_62 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (complexAnalyticDef_62 t).subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 (complexAnalyticDef_62 t).subscheme ((complexAnalyticDef_62 t).subschemeι ≫ S.schemesCurvesDef_454 (t + 1)) J T.mult
          (⇑(complexAnalyticDef_62 t).subschemeι ⁻¹' S.schemesCurvesDef_342 j (t + 1))
          ((S.center (t + 1)).comap (complexAnalyticDef_62 t).subschemeι)) :
    IsSchemesCurvesPropPred94 T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.IsAbsEqPred4 t).IdealSheafData) CoreArithmeticNs646
      (fun t' _ => complexAnalyticDef_62 t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h_step_hyp_62540
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h_step_hyp_14808 t (by omega)
  · intro _
    refine ⟨?_, h4, h_eq_hyp_1048⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822, hlen]
    exact core_arithmetic_eq_lem_23628
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem schemes_curves_eq_of_ideal_closed_lem_12 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (idealSchemeIdealDef_14 f I).comap f = I :=
  schemes_curves_eq_of_ideal_closed_lem_22 f I

private theorem schemes_curves_eq_of_ideal_scheme_lem_862 {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : IsIdealAbsIdealIffPred2 I m = (∅ : Set ↥Y)) :
    IsIdealAbsIdealIffPred2 (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_108, h, Set.preimage_empty]

private theorem schemes_curves_prop_of_ideal_closed_lem_40 {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (h_step_hyp_14584 : Set ↥Y)
    (h_step_hyp_18388 ZY : Y.IdealSheafData)
    (hp : mvpolyPolyIdealDef_20 = f ≫ polynomial_rings_eq_lem_6492)
    (h_mem_hyp_1476 : Mem ⊆ ⇑f ⁻¹' h_step_hyp_14584)
    (hIY : h_step_hyp_18388.comap f = I)
    (h_le_hyp_10358 : ZY = idealSchemeIdealDef_14 f Z)
    (hnz : SchemesCurvesNs420 I)
    (h_eq_hyp_6184 : SchemesCurvesNs542 X mvpolyPolyIdealDef_20 I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      SchemesCurvesNs420 J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ h_step_hyp_14584 →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (h_step_hyp_18388.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      SchemesCurvesNs542 (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ polynomial_rings_eq_lem_6492) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_step_hyp_14584)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ polynomial_rings_eq_lem_6492 =
      (schemeClosedSchemeDef f).hom ≫ mvpolyPolyIdealDef_20 := by
    rw [hp, ← Category.assoc, scheme_eq_of_closed_lem_30]
  have coreArithmeticDef_2274 : I.comap (schemeClosedSchemeDef f).hom =
      h_step_hyp_18388.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← scheme_eq_of_closed_lem_30 f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (schemeClosedSchemeDef f).hom,
    schemes_curves_prop_of_ideal_scheme_lem_230 (schemeClosedSchemeDef f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) coreArithmeticDef_2274
  · have h_eq_hyp_4830 := SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_200 (schemeClosedSchemeDef f) hpe h_eq_hyp_6184
    have hsub : ⇑(schemeClosedSchemeDef f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_step_hyp_14584 := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := h_mem_hyp_1476 hx
      rw [Set.mem_preimage] at h2
      have polynomial_rings_eq_lem_496 : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(schemeClosedSchemeDef f).hom x) := by
        rw [← scheme_eq_of_closed_lem_30 f]
        simp
      rw [Set.mem_preimage, polynomial_rings_eq_lem_496]
      exact h2
    have h_step_hyp_56416 : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (schemeClosedSchemeDef f).hom := by
      rw [h_le_hyp_10358, ← scheme_eq_of_closed_lem_30 f, Scheme.IdealSheafData.comap_comp,
        schemes_curves_eq_of_ideal_closed_lem_12 f Z]
    rw [h_step_hyp_56416]
    exact schemes_curves_prop_of_ideal_scheme_lem_288 hsub h_eq_hyp_4830

private theorem schemes_curves_prop_lem_28 {T : SchemesCurvesNs932.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.ArtinGaloisNs56) (hlen : S.length = 0)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSchemePropPred2 (S.schemesCurvesDef_454 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    IsSchemesCurvesPropPred94 T j hj S := by
  refine schemes_curves_prop_of_ideal_supp_lem_16 j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.IsAbsEqPred4 t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : IsIdealAbsIdealIffPred2 (S.ideal 0) T.mult = (∅ : Set ↥(S.IsAbsEqPred4 0)) := by
      rw [SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
      exact schemes_curves_eq_of_ideal_scheme_lem_862 S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem scheme_prop_of_ideal_lem_8 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj I₀ E₀ s hpr
          (t + 1)) =
      idealIdealSchemeDef_4
        ((SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj I₀ E₀ s hpr).map t)
        ((SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length := by
    rw [show (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length = s.length from
      SchemesCurvesDataNs.schemes_curves_eq_lem_2732 s]
    exact ht
  exact schemes_curves_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres schemes_curves_eq_lem_3704 hpr t hlt

private def schemesCurvesDef_444 (hres : SchemesCurvesNs810.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).IsAbsEqPred4
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr t)

private theorem schemes_curves_prop_lem_416 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).length =
      s.length :=
  SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_212 hres schemes_curves_eq_lem_3704 T j hj
    (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr

private theorem schemes_curves_prop_lem_1606 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemesCurvesNs70.idealDef_124 T j hj = ⊤)
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsIdealSchemePropPred2
        ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 t)
        (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t) :=
  h_step_hyp_22504.prop_fld_826 T hV hO hD j hj htop h_step_hyp_914 s hpr artin_galois_eq_lem_782

private theorem schemes_curves_prop_lem_420 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
          artin_galois_eq_lem_782).isoZero.hom :=
  h_step_hyp_22504.scheme_eq_lem_322 T j hj s hpr artin_galois_eq_lem_782

private theorem schemes_curves_prop_lem_978 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).center t =
      idealSchemeIdealDef_14 (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr t)
        (s.center t) :=
  SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_422 hres schemes_curves_eq_lem_3704
    T j hj (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr t

private theorem schemes_curves_prop_lem_750 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
          artin_galois_eq_lem_782).center t).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 t)) ⊆
      ((schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 t)) := by
  have := SchemesCurvesNs70.closed_prop_of_ideal_lem hres
    schemes_curves_eq_lem_3704 T j hj (SchemesCurvesNs70.idealDef_126 T)
    (SchemesCurvesNs70.idealDef_74 T) s hpr t
  rw [schemes_curves_prop_lem_978 hres T j hj s hpr artin_galois_eq_lem_782 t]
  exact h_step_hyp_22504.prop_fld_2352 _ _
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr t) (s.center t)

private theorem schemes_curves_lt_lem_32 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 (t + 1) =
        idealIdealSchemeDef_4
          (((SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s
                hpr).idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
              artin_galois_eq_lem_782).schemesCurvesDef_138.schemesCurvesDef_78 t)
          (((SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s
                hpr).idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
              artin_galois_eq_lem_782).schemesCurvesDef_138.center t)
          (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t) := by
  intro t ht
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
  exact scheme_prop_of_ideal_lem_8 hres T j hj (SchemesCurvesNs70.idealDef_126 T)
    (SchemesCurvesNs70.idealDef_74 T) s hpr t ht

private theorem schemes_curves_prop_lem_230
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemesCurvesNs70.idealDef_124 T j hj = ⊤)
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hfin : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsIdealAbsIdealIffPred2
        ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).ideal
          s.length) T.mult ∩
      ((schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 s.length).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 s.length)) = ∅ :=
  h_step_hyp_52744.schemes_curves_prop_of_ideal_lem_310 T hV hO hD j hj htop h_step_hyp_914 s hpr hfin

private theorem schemes_curves_prop_lem_1066 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemesCurvesNs70.idealDef_124 T j hj = ⊤)
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (h_eq_hyp_6184 : ∀ t < s.length,
      SchemesCurvesNs542 (s.IsAbsEqPred4 t) (s.schemesCurvesDef_454 t) (s.ideal t) T.mult (s.IsSuppIffPred t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subscheme.IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥(schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subscheme,
            (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subschemeι x ∉
                (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
                  artin_galois_eq_lem_782).schemesCurvesDef_342 j t →
              ∃ V : (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
                      artin_galois_eq_lem_782).ideal t).comap
                    (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subscheme
          ((schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subschemeι ≫
            (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
              artin_galois_eq_lem_782).schemesCurvesDef_454 t) J T.mult
          (⇑(schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subschemeι ⁻¹'
            (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
              artin_galois_eq_lem_782).schemesCurvesDef_342 j t)
          (((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
            artin_galois_eq_lem_782).center t).comap (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782 t).subschemeι) := by
  intro t ht
  have := SchemesCurvesNs70.closed_prop_of_ideal_lem hres
    schemes_curves_eq_lem_3704 T j hj (SchemesCurvesNs70.idealDef_126 T)
    (SchemesCurvesNs70.idealDef_74 T) s hpr t
  exact schemes_curves_prop_of_ideal_closed_lem_40
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr t)
    (s.schemesCurvesDef_454 t)
    ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 t)
    (s.ideal t) (s.center t) T.mult (s.IsSuppIffPred t)
    ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr
      artin_galois_eq_lem_782).schemesCurvesDef_342 j t)
    ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).ideal t)
    ((SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782).center t)
    (h_step_hyp_22504.schemes_curves_eq_lem_3132 T j hj s hpr artin_galois_eq_lem_782 t)
    (h_step_hyp_22504.schemes_curves_subset_lem_14 T j hj s hpr artin_galois_eq_lem_782 t ht)
    (h_step_hyp_52744.prop_fld_1474 T hV hO hD j hj htop h_step_hyp_914 s hpr t (le_of_lt ht))
    (schemes_curves_prop_lem_978 hres T j hj s hpr artin_galois_eq_lem_782 t)
    (SchemesCurvesNs590.schemes_curves_le_lem_90 ideal_scheme_eq_lem_54 h_step_hyp_914 s t (le_of_lt ht))
    (h_eq_hyp_6184 t ht)

private theorem schemes_curves_prop_lem_568 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemesCurvesNs70.idealDef_124 T j hj = ⊤)
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (h_eq_hyp_6184 : ∀ t < s.length,
      SchemesCurvesNs542 (s.IsAbsEqPred4 t) (s.schemesCurvesDef_454 t) (s.ideal t) T.mult (s.IsSuppIffPred t) (s.center t))
    (hfin : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsSchemesCurvesPropPred94 T j hj
      (SchemesCurvesNs70.schemesCurvesDef_430 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782) :=
  schemes_curves_prop_of_ideal_supp_lem_16 j hj _ s.length (schemesCurvesDef_444 hres T j hj s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_416 hres T j hj s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_1606 hres h_step_hyp_22504 T hV hO hD j hj htop h_step_hyp_914 s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_420 hres h_step_hyp_22504 T j hj s hpr artin_galois_eq_lem_782)
    (fun t _ => schemes_curves_prop_lem_750 hres h_step_hyp_22504 T j hj s hpr artin_galois_eq_lem_782 t)
    (schemes_curves_lt_lem_32 hres T j hj s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_230 hres h_step_hyp_52744 T hV hO hD j hj htop h_step_hyp_914 s hpr artin_galois_eq_lem_782 hfin)
    (schemes_curves_prop_lem_1066 hres h_step_hyp_52744 h_step_hyp_22504 T hV hO hD j hj htop h_step_hyp_914 s hpr artin_galois_eq_lem_782 h_eq_hyp_6184)

private def schemesCurvesDef_416 (hres : SchemesCurvesNs810.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782).IsAbsEqPred4
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t)

private theorem schemes_curves_prop_lem_1676 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_212 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)

private theorem schemes_curves_prop_lem_524 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782).isoZero =
      Iso.refl T.scheme :=
  SchemesCurvesNs430.schemes_curves_eq_lem_3612 (SchemesCurvesNs70.idealDef_124 T j hj) hb
    (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)

private theorem schemes_curves_prop_lem_1450 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782).center 0 =
      SchemesCurvesNs70.idealDef_124 T j hj :=
  SchemesCurvesNs430.schemes_curves_eq_lem_108 (SchemesCurvesNs70.idealDef_124 T j hj) hb
    (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)

private theorem schemes_curves_prop_lem_260 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (schemes_curves_prop_lem_524 hres T j hj hb s hpr artin_galois_eq_lem_782)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem schemes_curves_prop_lem_394 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).center 0).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
            artin_galois_eq_lem_782).isoZero.hom).support) :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 0)) := by
  rw [schemes_curves_prop_lem_1450 hres T j hj hb s hpr artin_galois_eq_lem_782,
    schemes_curves_prop_lem_260 hres T j hj hb s hpr artin_galois_eq_lem_782]
  exact h_step_hyp_22504.prop_fld_1836 T hV j hj

private theorem schemes_curves_prop_lem_1092
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).isoZero.hom).subschemeι ⁻¹'
      ((((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).center 0).support) :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 0))) := by
  rw [schemes_curves_prop_lem_1450 hres T j hj hb s hpr artin_galois_eq_lem_782,
    schemes_curves_prop_lem_260 hres T j hj hb s hpr artin_galois_eq_lem_782]
  exact h_step_hyp_22504.prop_fld_2398 T hV j hj

private theorem schemes_curves_prop_lem_1546 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
        artin_galois_eq_lem_782).center (t + 1) =
      idealSchemeIdealDef_14 (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
        (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t)
        (s.center t) :=
  SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_422 hres schemes_curves_eq_lem_3704
    T j hj (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t

private theorem schemes_curves_prop_lem_1120 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).center (t + 1)).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 (t + 1))) ⊆
      ((schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 (t + 1))) := by
  have := SchemesCurvesNs70.closed_prop_of_ideal_lem hres
    schemes_curves_eq_lem_3704 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
    (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t
  rw [schemes_curves_prop_lem_1546 hres T j hj hb s hpr artin_galois_eq_lem_782 t]
  exact h_step_hyp_22504.prop_fld_2352 _ _
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t)
    (s.center t)

private theorem scheme_lt_lem_2 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
            (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr
            (t + 1)) =
        idealIdealSchemeDef_4
          ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
              (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).map (t + 1))
          ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
              (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr
              t)) := by
  intro t ht
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_2086, SchemesCurvesNs430.scheme_eq_lem_2]
  exact scheme_prop_of_ideal_lem_8 hres T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
    (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t ht

private theorem schemes_curves_prop_lem_1218 (hres : SchemesCurvesNs810.{u})
    (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 (t + 1) =
        idealIdealSchemeDef_4
          (((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                  (SchemesCurvesNs70.idealDef_6 T j hj)
                  (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealSchemeDef_92
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.schemesCurvesDef_78 (t + 1))
          (((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                  (SchemesCurvesNs70.idealDef_6 T j hj)
                  (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealSchemeDef_92
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.center (t + 1))
          (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t) := by
  intro t ht
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
  exact scheme_lt_lem_2 hres T j hj hb s hpr t ht

private theorem schemes_curves_prop_lem_1368 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (coeff_ne_zero_of_val_lem : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsIdealSchemePropPred2
        ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1))
        (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t) :=
  h_step_hyp_22504.prop_fld_2380 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr artin_galois_eq_lem_782

private theorem schemes_curves_prop_lem_46 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
            artin_galois_eq_lem_782).isoZero.hom).comap
        ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).schemesCurvesDef_78 0) :=
  h_step_hyp_22504.schemes_curves_prop_lem_636 T j hj hb s hpr artin_galois_eq_lem_782

private theorem schemes_curves_prop_lem_892
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (coeff_ne_zero_of_val_lem : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hfin : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsIdealAbsIdealIffPred2
        ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).ideal (s.length + 1)) T.mult ∩
      ((schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 s.length).support :
        Set ↥((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
          artin_galois_eq_lem_782).IsAbsEqPred4 (s.length + 1))) = ∅ :=
  h_step_hyp_52744.schemes_curves_prop_lem_1484 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr hfin

private theorem schemes_curves_prop_lem_968 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (coeff_ne_zero_of_val_lem : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (h_eq_hyp_6184 : ∀ t < s.length,
      SchemesCurvesNs542 (s.IsAbsEqPred4 t) (s.schemesCurvesDef_454 t) (s.ideal t) T.mult (s.IsSuppIffPred t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subscheme.IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥(schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subscheme,
            (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subschemeι x ∉
                (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
                  artin_galois_eq_lem_782).schemesCurvesDef_342 j (t + 1) →
              ∃ V : (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
                      artin_galois_eq_lem_782).ideal (t + 1)).comap
                    (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subscheme
          ((schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subschemeι ≫
            (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
              artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1)) J T.mult
          (⇑(schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subschemeι ⁻¹'
            (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
              artin_galois_eq_lem_782).schemesCurvesDef_342 j (t + 1))
          (((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
            artin_galois_eq_lem_782).center (t + 1)).comap
              (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782 t).subschemeι) := by
  intro t ht
  have := SchemesCurvesNs70.closed_prop_of_ideal_lem hres
    schemes_curves_eq_lem_3704 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
    (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t
  exact schemes_curves_prop_of_ideal_closed_lem_40
    (SchemesCurvesNs70.idealDef_80 hres schemes_curves_eq_lem_3704 T j hj
      (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t)
    (s.schemesCurvesDef_454 t)
    ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
      artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1))
    (s.ideal t) (s.center t) T.mult (s.IsSuppIffPred t)
    ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
      artin_galois_eq_lem_782).schemesCurvesDef_342 j (t + 1))
    ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
      artin_galois_eq_lem_782).ideal (t + 1))
    ((SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
      artin_galois_eq_lem_782).center (t + 1))
    (h_step_hyp_22504.schemes_curves_prop_lem_266 T j hj hb s hpr artin_galois_eq_lem_782 t)
    (h_step_hyp_22504.schemes_curves_prop_lem_932 T j hj hb s hpr artin_galois_eq_lem_782 t ht)
    (h_step_hyp_52744.prop_fld_884 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr t (le_of_lt ht))
    (schemes_curves_prop_lem_1546 hres T j hj hb s hpr artin_galois_eq_lem_782 t)
    (SchemesCurvesNs590.schemes_curves_le_lem_90 ideal_scheme_eq_lem_54 h_step_hyp_914 s t (le_of_lt ht))
    (h_eq_hyp_6184 t ht)

private theorem schemes_curves_prop_lem_1250 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (hO : T.IsSchemesCurvesIffPred20) (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length)
    (coeff_ne_zero_of_val_lem : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))
    (h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
        (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s
          hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (h_eq_hyp_6184 : ∀ t < s.length,
      SchemesCurvesNs542 (s.IsAbsEqPred4 t) (s.schemesCurvesDef_454 t) (s.ideal t) T.mult (s.IsSuppIffPred t) (s.center t))
    (hfin : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsSchemesCurvesPropPred94 T j hj
      (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782) :=
  schemes_curves_prop_of_ideal_supp_lem_52 j hj _ s.length (schemes_curves_prop_lem_1676 hres T j hj hb s hpr artin_galois_eq_lem_782)
    ((T.boundary.get ⟨j, hj⟩).comap
      (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782).isoZero.hom)
    (schemesCurvesDef_416 hres T j hj hb s hpr artin_galois_eq_lem_782)
    (h_step_hyp_22504.prop_fld_1706 T hV j hj
      (SchemesCurvesNs70.schemesCurvesDef_122 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782))
    (schemes_curves_prop_lem_1368 hres h_step_hyp_22504 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr artin_galois_eq_lem_782)
    rfl
    (schemes_curves_prop_lem_394 hres h_step_hyp_22504 T hV j hj hb s hpr artin_galois_eq_lem_782)
    (fun t _ => schemes_curves_prop_lem_1120 hres h_step_hyp_22504 T j hj hb s hpr artin_galois_eq_lem_782 t)
    (schemes_curves_prop_lem_1092 hres h_step_hyp_22504 T hV j hj hb s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_46 hres h_step_hyp_22504 T j hj hb s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_1218 hres T j hj hb s hpr artin_galois_eq_lem_782)
    (schemes_curves_prop_lem_892 hres h_step_hyp_52744 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr artin_galois_eq_lem_782 hfin)
    (schemes_curves_prop_lem_968 hres h_step_hyp_52744 h_step_hyp_22504 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914 s hpr artin_galois_eq_lem_782 h_eq_hyp_6184)

theorem ideal_exists_lem_6
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_22504 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.dim ≤ n → T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length,
              IsIdealSchemePropPred2 (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_454 t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).isoZero.hom ∧
          (∀ t < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length,
              ((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center t).support :
                  Set ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 t)) ⊆
                ((D t).support : Set ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 t))) ∧
          (b = true →
            0 < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center 0).support :
                Set ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 0)))) ∧
            D 1 = (D 0).comap (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_78 0)) ∧
          (∀ t < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                idealIdealSchemeDef_4 (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_78 t)
                  (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center t) (D t)) ∧
          (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).idealDef_48 T.mult ∩
              ((D ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length).support :
                Set ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4
                  ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length)) = ∅) ∧
          (∀ t < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              SchemesCurvesNs420 J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_342 j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              SchemesCurvesNs542 (D t).subscheme
                ((D t).subschemeι ≫ ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_454 t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).schemesCurvesDef_342 j t)
                ((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have h_step_hyp_50522 : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
  show IsSchemesCurvesPropPred94 T j hj ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T)
  rw [schemes_curves_eq_lem_576 hres L j T]
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemesCurvesNs70.schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704 T
      (fun S _ => L S) j hj hcs]
    exact schemes_curves_prop_lem_28 j hj
      (idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
      (schemes_curves_eq_zero_of_ideal_scheme_lem_4 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
      (h_step_hyp_22504.prop_fld_1706 T hV j hj
        (idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)) hcs
  · have h_eq_hyp_3624 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j T hV hj hO hD hcs with
      ⟨htop, hpr, h_eq_hyp_7102, heq⟩ | ⟨coeff_ne_zero_of_val_lem, hb, hpr, h_eq_hyp_7102, heq⟩
    · have h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs :=
        h_step_hyp_52744.prop_fld_1954 T hV hO hD j hj htop
      have h_lt_hyp_164 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_3624 j hj
          (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)) hdim
      have hfin : IsIdealAbsIdealIffPred2 ((L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).ideal
          (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).length) T.mult = ∅ := by
        have hr := hL.schemes_curves_prop_of_ideal_scheme_lem_80 (SchemesCurvesNs70.schemesCurvesDef_760 T j hj) h_step_hyp_914 h_lt_hyp_164
        rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822] at hr
        exact hr
      rw [heq h_eq_hyp_7102]
      exact schemes_curves_prop_lem_568 hres h_step_hyp_52744 h_step_hyp_22504 T hV hO hD j hj htop h_step_hyp_914
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr h_eq_hyp_7102
        (fun t ht => hL.cert (SchemesCurvesNs70.schemesCurvesDef_760 T j hj) h_step_hyp_914 h_lt_hyp_164 t ht) hfin
    · have h_step_hyp_914 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs :=
        h_step_hyp_52744.prop_fld_1320 T hV hO hD j hj coeff_ne_zero_of_val_lem
      have h_lt_hyp_164 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_3624 j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)) hdim
      have hfin : IsIdealAbsIdealIffPred2 ((L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).ideal
          (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length) T.mult = ∅ := by
        have hr := hL.schemes_curves_prop_of_ideal_scheme_lem_80 (SchemesCurvesNs70.schemesCurvesDef_400 T j hj) h_step_hyp_914 h_lt_hyp_164
        rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822] at hr
        exact hr
      rw [heq h_eq_hyp_7102]
      exact schemes_curves_prop_lem_1250 hres h_step_hyp_52744 h_step_hyp_22504 T hV hO hD j hj coeff_ne_zero_of_val_lem hb h_step_hyp_914
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr h_eq_hyp_7102
        (fun t ht => hL.cert (SchemesCurvesNs70.schemesCurvesDef_400 T j hj) h_step_hyp_914 h_lt_hyp_164 t ht) hfin

end SchemesCurvesNs936

end
