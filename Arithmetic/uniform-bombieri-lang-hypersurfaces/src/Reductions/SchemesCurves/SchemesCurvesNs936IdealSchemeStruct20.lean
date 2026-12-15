import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart12
import Reductions.SchemesCurves.SchemesCurvesNs936GoingUpSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936AbsLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart37
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart48
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IdealSchemeStruct20 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    SchemesCurvesNs108 p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      SchemesCurvesBaseNs2 (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      SchemesCurvesBaseNs2 p (idealSchemeIdealDef_14 H.subschemeι Z) (H :: N)

theorem schemes_curves_eq_of_ideal_scheme_lem_1106 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    idealAbsDef_28 k p r J = idealAbsDef_28 k q r J := by
  subst h
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_506 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    idealAbsDef_16 k p P r J = idealAbsDef_16 k q P r J := by
  subst h
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_860 {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    idealSchemeIdealDef_14 e.hom J = J.comap e.inv := by
  rw [SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_804 e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace SchemesCurvesNs70

theorem schemes_curves_eq_of_ideal_lem_290 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0 = T.schemesCurvesDef_52 := by
  have h0 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.schemesCurvesDef_52 = T.schemesCurvesDef_52 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_10]
    exact Category.id_comp T.schemesCurvesDef_52
  exact h0

private theorem ideal_eq_of_scheme_lem_2 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem schemes_curves_eq_of_ideal_lem_464 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0 = E₀ := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact ideal_eq_of_scheme_lem_2 E₀

theorem scheme_eq_of_ideal_lem_18 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [schemes_curves_eq_lem_2118 hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem schemes_curves_le_of_ideal_lem_30
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact schemes_curves_prop_of_scheme_lem_420 (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length := by
        rw [schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact schemes_curves_prop_of_ideal_scheme_lem_56 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).prop_fld_1030 n hlen)

theorem schemes_curves_prop_of_ideal_lem_52 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t) :=
  schemes_curves_le_of_ideal_lem_30 hres hno T j hj I₀ E₀ s hpr t ht

theorem scheme_le_of_ideal_lem_2 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        idealDef_80 hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (scheme_eq_of_ideal_lem_4
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem schemes_curves_prop_of_ideal_lem_398 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (l : ℕ) :
    idealDef_296 hres hno T j hj I₀ E₀ s hpr l 0 =
      idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀ := by
  unfold idealDef_296
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
  show (idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀
  simp

theorem schemes_curves_prop_of_ideal_lem_292 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 t =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t := by
  rfl

structure SchemesCurvesNs102 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) : Prop where
  prop_fld_694 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
  prop_fld_948 : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).length
  val_le_of_poly_coeff_lem : ∀ [h_step_hyp_11744 : AlgebraicGeometry.Smooth
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)]
      [h_finite_hyp_182 : AlgebraicGeometry.LocallyOfFiniteType
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) ≤
        ⨆ l ≤ n, idealAbsDef_16 T.base
          (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
  val_fld_3246 :
    List.map (fun D => D.comap (idealDef_80 hres hno T j hj I₀ E₀ s hpr t))
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) = s.boundary t
  val_fld_2922 : SchemesCurvesNs108 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)
  val_fld_6688 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)[j]'prop_fld_948 =
      Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
  schemes_curves_prop_lem_534 :
    AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)

namespace SchemesCurvesNs102

theorem schemes_curves_prop_of_ideal_lem_354 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := h_step_hyp_12018.prop_fld_694 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← schemes_curves_prop_of_ideal_lem_292 hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem schemes_curves_prop_of_ideal_lem_36 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  SchemesCurvesNs936.SchemesCurvesNs70.schemes_curves_exists_of_ideal_lem_26 hres hno T j hj I₀ E₀ s hpr t ht h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_354

private theorem schemes_curves_prop_of_scheme_lem_478 {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem schemes_curves_prop_of_ideal_lem_322 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (ht : t < s.length) :
    (↑((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      IsIdealAbsIdealIffPred2 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) T.mult := by
  have h_step_hyp_58268 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_hyp_12018.schemes_curves_prop_lem_534
  have h_finite_hyp_178 : AlgebraicGeometry.LocallyOfFiniteType
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have h_eq_hyp_5526 : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t
      = (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.schemesCurvesDef_52 :=
    (Category.assoc _ _ _).symm
  have h_lt_hyp_2028 : (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.schemesCurvesDef_52
      = (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) ≫ T.schemesCurvesDef_52 :=
    congrArg (fun f : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj t ⟶ T.scheme => f ≫ T.schemesCurvesDef_52)
      (schemes_curves_eq_lem_394 hres hno T j hj I₀ E₀ s hpr t)
  have h_norm_eq_hyp_12 : (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) ≫ T.schemesCurvesDef_52 = s.schemesCurvesDef_454 t :=
    (Category.assoc _ _ _).trans (SchemesCurvesNs590.schemes_curves_eq_lem_2644 s t).symm
  have hcomp := h_eq_hyp_5526.trans (h_lt_hyp_2028.trans h_norm_eq_hyp_12)
  have h_step_hyp_34724 : AlgebraicGeometry.Smooth (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
      schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    schemes_curves_prop_of_scheme_lem_478 hcomp
      (SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hV s t (le_of_lt ht))
  have hdom := h_step_hyp_12018.val_le_of_poly_coeff_lem (T.mult - 1) (by omega)
  have h_step_hyp_11822 : ∀ l < T.mult,
      idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hl t
      (le_of_lt ht) h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_354 (fun i hi => h_step_hyp_12018.prop_fld_694 l (le_of_lt hl) i hi)
  intro x hx
  rw [supp_prop_of_ideal_lem_10 hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ IsIdealAbsIdealIffPred2 (s.ideal t) T.mult := by
    have matrix_linear_eq_lem_10524 := s.prop_fld_1038 t ht
    exact matrix_linear_eq_lem_10524 hy
  have hy2 : y ∈ IsIdealAbsIdealIffPred2
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_36 (le_of_lt ht)]
    exact hy1
  exact schemes_curves_mem_of_ideal_lem_72 T.base
    (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t)
    (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) hdom h_step_hyp_11822 y hy2

private theorem scheme_eq_of_closed_lem_32 {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_1122 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    idealSchemeIdealDef_14 g (idealSchemeIdealDef_14 f J) = idealSchemeIdealDef_14 (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem schemes_curves_prop_of_ideal_closed_lem_16 {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (PolynomialRingsNs988 : S.IdealSheafData) (ComplexAnalyticNs18 : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = ComplexAnalyticNs18)
    (h_step_hyp_59650 : SchemesCurvesNs108 p (Scheme.Hom.ker ι :: N))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : SchemesCurvesBaseNs2 q PolynomialRingsNs988 ComplexAnalyticNs18)
    (hlift : IdealSchemeStruct20.{u}) :
    SchemesCurvesBaseNs2 p (idealSchemeIdealDef_14 ι PolynomialRingsNs988) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := scheme_eq_of_closed_lem_32 ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) ComplexAnalyticNs18
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 ((Scheme.Hom.ker ι).subschemeι ≫ p) (PolynomialRingsNs988.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := schemes_curves_eq_of_ideal_scheme_lem_300 q e.symm PolynomialRingsNs988 ComplexAnalyticNs18 polynomial_rings_le_of_mvpoly_poly_lem_152
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N h_step_hyp_59650 (PolynomialRingsNs988.comap e.inv) IsConvexMeasureExistsPred82
  have h_step_hyp_6472 : idealSchemeIdealDef_14 (Scheme.Hom.ker ι).subschemeι (PolynomialRingsNs988.comap e.inv)
      = idealSchemeIdealDef_14 ι PolynomialRingsNs988 := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_860 e PolynomialRingsNs988, schemes_curves_eq_of_ideal_scheme_lem_1122 e.hom _ PolynomialRingsNs988, he]
  rwa [h_step_hyp_6472] at hfin

theorem schemes_curves_prop_of_ideal_lem_160 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : IdealSchemeStruct20.{u}) (ht : t < s.length) :
    SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ::
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_hyp_12018.schemes_curves_prop_lem_534
  have h_step_hyp_39948 : SchemesCurvesNs108 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ::
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) := by
    have h1 := schemes_curves_prop_of_ideal_scheme_lem_372 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) j h_step_hyp_12018.prop_fld_948 h_step_hyp_12018.val_fld_2922
    rwa [schemes_curves_prop_lem_928 _ _ h_step_hyp_12018.prop_fld_948, h_step_hyp_12018.val_fld_6688] at h1
  have h_eq_hyp_5526 : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t
      = (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.schemesCurvesDef_52 :=
    (Category.assoc _ _ _).symm
  have h_lt_hyp_2028 : (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.schemesCurvesDef_52
      = (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) ≫ T.schemesCurvesDef_52 :=
    congrArg (fun f : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj t ⟶ T.scheme => f ≫ T.schemesCurvesDef_52)
      (schemes_curves_eq_lem_394 hres hno T j hj I₀ E₀ s hpr t)
  have h_norm_eq_hyp_12 : (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) ≫ T.schemesCurvesDef_52 = s.schemesCurvesDef_454 t :=
    (Category.assoc _ _ _).trans (SchemesCurvesNs590.schemes_curves_eq_lem_2644 s t).symm
  have hq : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
      schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t = s.schemesCurvesDef_454 t :=
    h_eq_hyp_5526.trans (h_lt_hyp_2028.trans h_norm_eq_hyp_12)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 t) (s.center t) (s.boundary t) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem t ht
  rw [schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t]
  exact schemes_curves_prop_of_ideal_closed_lem_16 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.schemesCurvesDef_454 t) hq (s.center t)
    (s.boundary t) (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)
    h_step_hyp_12018.val_fld_3246 h_step_hyp_39948 polynomial_rings_le_of_mvpoly_poly_lem_152 hlift

theorem schemes_curves_prop_of_ideal_lem_80 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : IdealSchemeStruct20.{u}) (ht : t < s.length) :
    SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) := by
  have hcons := schemes_curves_prop_of_ideal_lem_160 h_step_hyp_12018 hlift ht
  refine schemes_curves_prop_of_ideal_scheme_lem_548 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) j h_step_hyp_12018.prop_fld_948 ?_
  rw [schemes_curves_prop_lem_928 _ j h_step_hyp_12018.prop_fld_948, h_step_hyp_12018.val_fld_6688]
  exact hcons

theorem schemes_curves_prop_of_ideal_lem_86
    {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_step_hyp_19534 : AlgebraicGeometry.Smooth
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52) := h_step_hyp_12018.schemes_curves_prop_lem_534
    have h_step_hyp_30736 : AlgebraicGeometry.IsNoetherian
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have deriv_coeff_nat_deg_le_lem_6 := schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hlt t
      (le_of_lt ht) h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_354 (h_step_hyp_12018.prop_fld_694 l hl)
    have hcos := schemes_curves_subset_of_ideal_scheme_lem_8 T.base
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) l T.mult hlt deriv_coeff_nat_deg_le_lem_6
    have h_step_hyp_30152 := (schemes_curves_prop_of_ideal_lem_322 h_step_hyp_12018 h_step_hyp_48842 hm hV ht).trans hcos
    have hlen : t < (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact SchemesCurvesNs430.ideal_prop_of_supp_lem (idealDef_220 hres hno T j hj I₀ E₀ s hpr)
      T.schemesCurvesDef_52 (idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀) (T.mult - l) t hlen
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) (schemes_curves_prop_of_ideal_lem_80 h_step_hyp_12018 hlift ht) h_step_hyp_30152
  · refine ⟨(idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem schemes_curves_prop_of_ideal_lem_386 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_step_hyp_19534 : AlgebraicGeometry.Smooth
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) := h_step_hyp_12018.schemes_curves_prop_lem_534
    have deriv_coeff_nat_deg_le_lem_6 := schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hlt t
      (le_of_lt ht) h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_354 (h_step_hyp_12018.prop_fld_694 l hl)
    have hcos := schemes_curves_subset_of_ideal_scheme_lem_8 T.base
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) l T.mult hlt deriv_coeff_nat_deg_le_lem_6
    exact schemes_curves_le_of_ideal_supp_lem_8 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) (schemes_curves_prop_of_ideal_lem_80 h_step_hyp_12018 hlift ht)
      (T.mult - l) ((schemes_curves_prop_of_ideal_lem_322 h_step_hyp_12018 h_step_hyp_48842 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end SchemesCurvesNs102

private theorem ideal_eq_of_scheme_lem_56 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem schemes_curves_prop_of_ideal_lem_50 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j]'h_le_hyp_9772 = T.boundary[j]'hj)
    (h_step_hyp_56414 : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr 0 := by
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0 = E₀ :=
    schemes_curves_eq_of_ideal_lem_464 hres hno T j hj I₀ E₀ s hpr
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0 = T.schemesCurvesDef_52 :=
    schemes_curves_eq_of_ideal_lem_290 hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.schemesCurvesDef_52 :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52›
  have h_eq_hyp_5294 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0 = I₀ := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have h_step_hyp_61668 : (idealDef_18 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (idealDef_18 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    h_step_hyp_61668.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) h_step_hyp_56414)
  have h_step_hyp_38058 : List.map (fun D : (idealDef_18 T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (idealDef_18 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (idealDef_18 T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) polynomial_rings_le_of_mvpoly_poly_lem_152).trans
      (ideal_eq_of_scheme_lem_56 s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { prop_fld_694 := ?_
      prop_fld_948 := by rw [supp_coeff_le_of_mvpoly_poly_lem_80]; exact h_le_hyp_9772
      val_le_of_poly_coeff_lem := ?_
      val_fld_3246 := ?_
      val_fld_2922 := ?_
      val_fld_6688 := ?_
      schemes_curves_prop_lem_534 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0)
        = idealAbsDef_28 T.base T.schemesCurvesDef_52 n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0) :=
      schemes_curves_eq_of_ideal_scheme_lem_1106 _ _ polynomial_rings_eq_of_mvpoly_poly_lem_560 n _
    have h2 : idealAbsDef_28 T.base T.schemesCurvesDef_52 n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0)
        = idealAbsDef_28 T.base T.schemesCurvesDef_52 n I₀ := by
      rw [h_eq_hyp_5294]
    have h3 : idealAbsDef_28 T.base T.schemesCurvesDef_52 n I₀
        = idealDef_296 hres hno T j hj I₀ E₀ s hpr n 0 :=
      (schemes_curves_prop_of_ideal_lem_398 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, schemes_curves_eq_of_ideal_scheme_lem_418]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [supp_coeff_le_of_mvpoly_poly_lem_80, schemes_curves_eq_lem_2118 hres hno T j hj I₀ E₀ s hpr,
      SchemesCurvesNs590.boundary_zero s]
    exact h_step_hyp_38058.symm
  · rw [supp_coeff_le_of_mvpoly_poly_lem_80, polynomial_rings_eq_of_mvpoly_poly_lem_560]
    exact h_step_hyp_40588
  · rw [scheme_eq_of_ideal_lem_18 hres hno T j hj I₀ E₀ s hpr]
    simp only [supp_coeff_le_of_mvpoly_poly_lem_80]
    exact h_eq_hyp_5016
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    exact ‹AlgebraicGeometry.Smooth T.schemesCurvesDef_52›

end SchemesCurvesNs70

end SchemesCurvesNs936

end
