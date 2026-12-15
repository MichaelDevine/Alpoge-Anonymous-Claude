import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

noncomputable abbrev schemesCurvesDef_760 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    SchemesCurvesNs932.{u} :=
  idealDef_18 T j hj (idealDef_126 T) (idealDef_74 T)

noncomputable abbrev schemesCurvesDef_400 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    SchemesCurvesNs932.{u} :=
  idealDef_18 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)

theorem schemes_curves_prop_lem_508 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.schemes_curves_eq_lem_40

noncomputable def idealDef_220 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    SchemesCurvesNs430 T.scheme :=
  closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr

noncomputable def idealDef_80 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (n : ℕ) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.obj n ⟶
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj n :=
  closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr n

theorem schemes_curves_eq_of_ideal_lem_422 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (n : ℕ) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n =
      idealSchemeIdealDef_14 (idealDef_80 hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact schemes_curves_eq_of_closed_supp_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr n

theorem closed_prop_of_ideal_lem
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (idealDef_80 hres hno T j hj I₀ E₀ s hpr n) := by
  exact closed_prop_of_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr n

theorem schemes_curves_eq_of_ideal_lem_212 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr

end SchemesCurvesNs70

structure SchemesCurvesStruct208 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) : Prop where
  prop_fld_332 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.IsSchemesCurvesIffPred20 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * J = T.ideal
  prop_fld_764 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  prop_fld_2188 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  schemes_curves_prop_lem_1190 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
  schemes_curves_lt_of_ideal_lem_2 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).dim < T.dim
  prop_fld_1954 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs
  prop_fld_1320 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ → (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs
  prop_fld_822 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).obj i),
          idealIdealDef_62 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  prop_fld_1598 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).obj i),
          idealIdealDef_62 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  schemes_curves_prop_of_ideal_lem_310 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = (∅ : Set ↥(s.IsAbsEqPred4 s.length)) →
        (IsIdealAbsIdealIffPred2 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr
                s.length)).support :
              Set ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                (SchemesCurvesNs70.idealDef_74 T) s hpr).obj s.length))) = ∅
  schemes_curves_prop_lem_1484 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = (∅ : Set ↥(s.IsAbsEqPred4 s.length)) →
        (IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                  (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr
                s.length)).support :
              Set ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr).obj s.length))) = ∅
  prop_fld_1254 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → 1 ≤ T.mult → ∀ s : T.ArtinGaloisNs56,
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred
  prop_fld_1376 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred)
        (hc' : d'.IsSuppSchemeLtPred),
        SchemesCurvesNs566 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
        SchemesCurvesNs566 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
          (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_482 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred)
        (hc' : d'.IsSuppSchemeLtPred),
        SchemesCurvesNs138 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
        SchemesCurvesNs138 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
          (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_1474 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult i).comap
            (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr i) = s.ideal i
  prop_fld_884 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
              (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult
              (i + 1)).comap
            (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr i) = s.ideal i
  prop_fld_2008 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.injDef L f).CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.injDef L f).boundary.length),
      SchemesCurvesNs70.idealDef_124 (T.injDef L f) j hj' =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap
          (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  prop_fld_798 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.schemeDef_36 Y q h).boundary.length),
      SchemesCurvesNs70.idealDef_124 (T.schemeDef_36 Y q h) j hj' =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap h
  schemes_curves_prop_of_ideal_lem_230 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).CoreArithmeticModelNs →
      T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤
  abs_subset_lem_16 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}
  prop_fld_1466 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((SchemesCurvesNs70.idealDef_124 T j hj).subschemeι ≫ T.schemesCurvesDef_52)
  schemes_curves_prop_lem_1012 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) T.boundary
  prop_fld_2036 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme)) ⊆
        IsIdealAbsIdealIffPred2 T.ideal T.mult

end SchemesCurvesNs936
