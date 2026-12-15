import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart83
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqClosed
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_eq_of_ideal_scheme_lem_272 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : SchemesCurvesNs430 X) (h : d.SchemesCurvesNs808 p I m E) (n : ℕ) :
    ((d.idealSchemeDef_92 p I m E h).schemesCurvesDef_138).schemesCurvesDef_52 n = d.proj n :=
  SchemesCurvesNs430.abs_eq_lem_860 d n

private theorem schemes_curves_eq_of_closed_supp_lem_4 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    closedSuppDef_2 ι d hres hno prop_fld_860 n ≫ (closedSuppDef ι d hres hno prop_fld_860).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (closedSuppDef ι d hres hno prop_fld_860).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (schemes_curves_eq_of_closed_supp_lem_10 ι d hres hno prop_fld_860)
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_10, SchemesCurvesNs430.schemes_curves_eq_lem_10, schemes_curves_eq_of_closed_supp_lem_18, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, SchemesCurvesNs430.schemes_curves_eq_lem_1588, ← Category.assoc,
      schemes_curves_eq_of_closed_supp_lem_2 ι d hres hno prop_fld_860 m, Category.assoc, ih, ← Category.assoc]

theorem schemes_curves_prop_of_ideal_lem_126
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t =
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := schemes_curves_eq_of_closed_supp_lem_4 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t
  have hconv : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj t
      = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.proj t :=
    SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_78 (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s) t
  rw [hconv]
  exact h

theorem schemes_curves_eq_lem_3132 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    SchemesCurvesNs590.schemesCurvesDef_454 s t =
      idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t ≫
        SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782) t := by
  have core_arithmetic_eq_lem_23628 := schemes_curves_prop_of_ideal_lem_126 hres hno T j hj
    (idealDef_126 T) (idealDef_74 T) s hpr t
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_4052] at core_arithmetic_eq_lem_23628
  have hB : (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_52 t =
      (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).proj t :=
    schemes_curves_eq_of_ideal_scheme_lem_272 _ artin_galois_eq_lem_782 t
  have h_step_hyp_11072 : SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782) t =
      (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).proj t ≫ T.schemesCurvesDef_52 := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact congrArg (fun f => f ≫ T.schemesCurvesDef_52) hB
  have e1 : idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t ≫
        ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).proj t ≫ T.schemesCurvesDef_52)
      = (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).proj t) ≫
            T.schemesCurvesDef_52 := (Category.assoc _ _ _).symm
  have e2 : (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).proj t) ≫ T.schemesCurvesDef_52
      = (s.schemesCurvesDef_52 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52 :=
    congrArg (fun f => f ≫ T.schemesCurvesDef_52) core_arithmetic_eq_lem_23628
  have matrix_linear_eq_lem_9940 : (s.schemesCurvesDef_52 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52
      = s.schemesCurvesDef_52 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    Category.assoc _ _ _
  rw [h_step_hyp_11072, SchemesCurvesNs590.schemes_curves_eq_lem_2644]
  exact ((e1.trans e2).trans matrix_linear_eq_lem_9940).symm

theorem schemes_curves_prop_lem_266 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    SchemesCurvesNs590.schemesCurvesDef_454 s t =
      idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
        SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) (t + 1) := by
  have core_arithmetic_eq_lem_23628 := schemes_curves_prop_of_ideal_lem_126 hres hno T j hj
    (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_4052] at core_arithmetic_eq_lem_23628
  have hA : (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_52 (t + 1) =
      (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr)).proj (t + 1) :=
    schemes_curves_eq_of_ideal_scheme_lem_272 _ artin_galois_eq_lem_782 (t + 1)
  have hB : (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_52 (t + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t :=
    hA.trans (SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_726 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr) t)
  have h_step_hyp_11072 : SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) (t + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t ≫
        T.schemesCurvesDef_52 := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact congrArg (fun f => f ≫ T.schemesCurvesDef_52) hB
  have e1 : idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
        ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t ≫
          T.schemesCurvesDef_52)
      = (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t) ≫
            T.schemesCurvesDef_52 := (Category.assoc _ _ _).symm
  have e2 : (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t) ≫
            T.schemesCurvesDef_52
      = (s.schemesCurvesDef_52 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52 :=
    congrArg (fun f => f ≫ T.schemesCurvesDef_52) core_arithmetic_eq_lem_23628
  have matrix_linear_eq_lem_9940 : (s.schemesCurvesDef_52 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52
      = s.schemesCurvesDef_52 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    Category.assoc _ _ _
  rw [h_step_hyp_11072, SchemesCurvesNs590.schemes_curves_eq_lem_2644]
  exact ((e1.trans e2).trans matrix_linear_eq_lem_9940).symm

private def IsIdealSuppSchemeNePred {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem supp_subset_of_ideal_scheme_lem_2 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ IsIdealSuppSchemeNePred L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem supp_ne_of_ideal_scheme_lem {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ IsIdealSuppSchemeNePred L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem closed_prop_lem_2 {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem closed_prop_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (IsIdealSuppSchemeNePred L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact closed_prop_lem_2 ((L.get i).support).2

private theorem schemes_curves_eq_of_scheme_lem_512 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem supp_iff_of_ideal_scheme_lem_20 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E) (t : ℕ) (x : ↥(s.IsAbsEqPred4 t)) :
    x ∈ SchemesCurvesNs590.IsSuppIffPred s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.IsAbsEqPred4 t))) := by
  constructor
  · intro hx
    unfold SchemesCurvesNs590.IsSuppIffPred at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold SchemesCurvesNs590.IsSuppIffPred
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_1080 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesNs590 p I m E) (j t : ℕ) :
    SchemesCurvesNs590.schemesCurvesDef_342 S j t = IsIdealSuppSchemeNePred (S.boundary t) j := rfl

private theorem supp_subset_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ IsIdealSuppSchemeNePred (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := supp_subset_of_ideal_scheme_lem_2 (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem supp_subset_of_ideal_scheme_lem_28 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ IsIdealSuppSchemeNePred (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := supp_subset_of_ideal_scheme_lem_2 (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem schemes_curves_eq_of_ideal_lem_214 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  schemes_curves_eq_of_closed_supp_lem_10 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr

private theorem schemes_curves_eq_of_ideal_lem_166 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    idealDef_80 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := schemes_curves_prop_of_ideal_lem_126 hres hno T j hj I₀ E₀ s hpr 0
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_4052, SchemesCurvesNs590.schemes_curves_eq_lem_120,
    SchemesCurvesNs430.schemes_curves_eq_lem_10] at h
  exact h

private theorem schemes_curves_eq_of_ideal_lem_514 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := h_step_hyp_51148 hres hno T j hj I₀ E₀ s hpr t
  rw [schemes_curves_eq_of_ideal_lem_422]
  exact schemes_curves_eq_of_ideal_closed_lem_10 (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem supp_prop_of_ideal_lem (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.IsAbsEqPred4 t))) := by
  ext x
  have h : x ∈ (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..
  rw [schemes_curves_eq_of_ideal_lem_514] at h
  exact h.symm

private theorem schemes_curves_prop_lem_472 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact schemes_curves_prop_of_scheme_lem_724 (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem schemes_curves_prop_of_ideal_lem_146 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.IsAbsEqPred4 i) :=
  @schemes_curves_prop_of_scheme_lem_856 _ s.toSchemesCurvesNs174 (schemes_curves_prop_lem_472 T j hj) i hi

private theorem schemes_curves_le_of_ideal_lem_52 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_le_hyp_9772 : j < E₀.length) :
    ∀ t, t ≤ s.length →
      SchemesCurvesNs590.IsSuppIffPred s t ⊆
        ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (supp_iff_of_ideal_scheme_lem_20 s 0 x).1 hx
      rw [SchemesCurvesNs590.boundary_zero] at hD
      obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD
      have h_step_hyp_10302 : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := h_eq_hyp_3386
      obtain ⟨D₁, h_le_hyp_11480, rfl⟩ := List.mem_map.1 h_step_hyp_10302
      have h_mem_hyp_764 : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take h_le_hyp_11480
      obtain ⟨i, hi, hij, h_eq_hyp_5016⟩ := List.mem_eraseIdx_iff_getElem.1 h_mem_hyp_764
      subst h_eq_hyp_5016
      have hlen0 : i < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0).length := by
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240]
        omega
      have h_step_hyp_28472 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
      have h_step_hyp_62996 : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have h_mem_hyp_2744 := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h_step_hyp_62996
      have h_mem_hyp_668 := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h_mem_hyp_2744
      have h_eq_hyp_322 := schemes_curves_eq_of_scheme_lem_512 (idealDef_80 hres hno T j hj I₀ E₀ s hpr 0)
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (schemes_curves_eq_of_ideal_lem_166 hres hno T j hj I₀ E₀ s hpr) x
      have h_step_hyp_54310 : ⇑(idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [h_eq_hyp_322]
        exact h_mem_hyp_668
      show ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr 0) x ∈
        IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0) j
      refine supp_subset_of_ideal_scheme_lem_2 _ j i hlen0 hij ?_
      rw [h_step_hyp_28472]
      exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr h_step_hyp_54310
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.IsAbsEqPred4 (n + 1)) :=
        schemes_curves_prop_of_ideal_lem_146 T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have h_step_hyp_57948 : ∀ y : ↥(s.IsAbsEqPred4 (n + 1)),
          ⇑((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.schemesCurvesDef_78 n) y) := by
        intro y
        exact schemes_curves_eq_of_scheme_lem_512 _ _ _ _
          (schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr n) y
      have h_exists_hyp_110 := supp_prop_of_ideal_lem hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (supp_iff_of_ideal_scheme_lem_20 s (n + 1) x).1 hx
      rw [SchemesCurvesNs590.prop_fld_34 s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD'
        have h_closed_hyp_86 : IsClosed (⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (n + 1)) j) :=
          (closed_prop_of_ideal_scheme_lem_4 _ _).preimage
            (idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [supp_eq_of_ideal_scheme_lem_6 (s.schemesCurvesDef_78 n) (s.center n) D₀] at hxD
        refine h_closed_hyp_86.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.schemesCurvesDef_78 n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 hy.1
        have hy2 : ⇑(s.schemesCurvesDef_78 n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).2 hcon)
        have h_eq_hyp_5528 := ihn ((supp_iff_of_ideal_scheme_lem_20 s n _).2 ⟨D₀, h_eq_hyp_3386, hy1⟩)
        have h_mem_hyp_962 : ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.schemesCurvesDef_78 n) y)
            ∈ IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n) j := h_eq_hyp_5528
        obtain ⟨i, hi, hij, hmem⟩ :=
          supp_ne_of_ideal_scheme_lem ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n) j h_mem_hyp_962
        have h_mem_hyp_438 : ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.schemesCurvesDef_78 n) y)
            ∉ ((((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 h_exists_hyp_110 (⇑(s.schemesCurvesDef_78 n) y)).1 hcon)
        have core_arithmetic_exists_lem_630 : ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
                ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n)
                (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n)[i]'hi)).support : Set _) := by
          rw [supp_eq_of_ideal_scheme_lem_6]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).2 ?_
            rw [h_step_hyp_57948 y]
            exact hmem
          · intro hcon
            have h_eventually_hyp_128 := (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 hcon
            rw [h_step_hyp_57948 y] at h_eventually_hyp_128
            exact h_mem_hyp_438 h_eventually_hyp_128
        have hlen : i < (List.map
            (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n))
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
                ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n))
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n))[i]'hlen
            = idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
                ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n)
                (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n)[i]'hi) := by
          simp
        have hfin := supp_subset_of_ideal_scheme_lem_4
          (List.map (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n))
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n))
          [idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (n + 1)) j
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144]
        exact hfin core_arithmetic_exists_lem_630
      · have h_step_hyp_47186 : D = idealIdealSchemeDef_24 (s.schemesCurvesDef_78 n) (s.center n) := by
          simpa using hD'
        subst h_step_hyp_47186
        rw [schemes_curves_eq_of_ideal_scheme_lem_404] at hxD
        have h_step_hyp_41392 : ⇑(s.schemesCurvesDef_78 n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 hxD
        have h_lt_hyp_2288 : j < (List.map
            (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n))
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ n)).length := by
          rw [List.length_map, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240]
          omega
        have hmem : ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map n)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [schemes_curves_eq_of_ideal_scheme_lem_404]
          refine (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).2 ?_
          rw [h_step_hyp_57948 x]
          exact (Set.ext_iff.1 h_exists_hyp_110 (⇑(s.schemesCurvesDef_78 n) x)).2 h_step_hyp_41392
        show ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (n + 1)) j
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144]
        exact supp_subset_of_ideal_scheme_lem_28 _ _ j h_lt_hyp_2288 hmem

private theorem schemes_curves_eq_lem_1818 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).boundary t =
      (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_24 T.boundary t :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2720 _ _ _ _ _ artin_galois_eq_lem_782 t

private theorem schemes_curves_prop_lem_1578 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary t =
      (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr)).idealAbsDef_24 T.boundary t :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2720 _ _ _ _ _ artin_galois_eq_lem_782 t

private theorem schemes_curves_prop_lem_486 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr)).idealAbsDef_24 T.boundary (t + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
        (idealDef_294 T j hj) s hpr).idealAbsDef_24 (idealDef_294 T j hj) t := by
  induction t with
  | zero =>
      rw [schemes_curves_prop_lem_1374, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
  | succ m ih =>
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, SchemesCurvesNs430.schemes_curves_eq_lem_2086,
        SchemesCurvesNs430.scheme_eq_lem_2]
      rfl

theorem schemes_curves_subset_lem_14 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    SchemesCurvesNs590.IsSuppIffPred s t ⊆
      ⇑(idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t) ⁻¹'
        SchemesCurvesNs590.schemesCurvesDef_342 (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782) j t := by
  have h_log_hyp_276 : idealDef_74 T = T.boundary := by simp [ideal_lt_lem_2]
  have h_le_hyp_9772 : j < (idealDef_74 T).length := by
    rw [h_log_hyp_276]
    exact hj
  have h_eq_hyp_1326 := schemes_curves_le_of_ideal_lem_52 hres hno T j hj (idealDef_126 T) (idealDef_74 T)
    s hpr h_le_hyp_9772 t (le_of_lt ht)
  have h1 : (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).boundary t =
      (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_24
        (idealDef_74 T) t := by
    rw [schemes_curves_eq_lem_1818]
    exact congrArg
      (fun E => (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_24 E t)
      h_log_hyp_276.symm
  have h_closed_hyp_32 : SchemesCurvesNs590.schemesCurvesDef_342 (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782) j t
      = IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_24
          (idealDef_74 T) t) j :=
    (schemes_curves_eq_of_ideal_scheme_lem_1080 _ j t).trans (congrArg (fun L => IsIdealSuppSchemeNePred L j) h1)
  rw [h_closed_hyp_32]
  exact h_eq_hyp_1326

theorem schemes_curves_prop_lem_932 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    SchemesCurvesNs590.IsSuppIffPred s t ⊆
      ⇑(idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t) ⁻¹'
        SchemesCurvesNs590.schemesCurvesDef_342 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) j (t + 1) := by
  have h_le_hyp_9772 : j < (idealDef_294 T j hj).length := by
    show j < (List.map (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have h_eq_hyp_1326 := schemes_curves_le_of_ideal_lem_52 hres hno T j hj (idealDef_6 T j hj)
    (idealDef_294 T j hj) s hpr h_le_hyp_9772 t (le_of_lt ht)
  have h1 : (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary (t + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).idealAbsDef_24
        (idealDef_294 T j hj) t := by
    rw [schemes_curves_prop_lem_1578, schemes_curves_prop_lem_486]
  have h_closed_hyp_32 : SchemesCurvesNs590.schemesCurvesDef_342 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) j (t + 1)
      = IsIdealSuppSchemeNePred ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
          s hpr).idealAbsDef_24 (idealDef_294 T j hj) t) j :=
    (schemes_curves_eq_of_ideal_scheme_lem_1080 _ j (t + 1)).trans (congrArg (fun L => IsIdealSuppSchemeNePred L j) h1)
  rw [h_closed_hyp_32]
  exact h_eq_hyp_1326

end SchemesCurvesNs70

end SchemesCurvesNs936

end
