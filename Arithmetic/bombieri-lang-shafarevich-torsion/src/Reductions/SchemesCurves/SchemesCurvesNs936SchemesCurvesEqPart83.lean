import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal16
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqBij
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936ConvexMeasureLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealExistsPrime
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart65
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_eq_of_ideal_scheme_lem_932 {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : idealIdealDef_16 (L ++ [D]) = idealIdealDef_16 L := by
  subst hD
  unfold idealIdealDef_16
  simp [List.filter_append]

private theorem schemes_curves_eq_of_ideal_scheme_lem_534 {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem schemes_curves_eq_of_ideal_scheme_lem_826 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem schemes_curves_eq_of_ideal_scheme_lem_926 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_eq_of_ideal_scheme_lem_392 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem scheme_eq_lem_328 {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem supp_scheme_eq_of_ideal_lem_2 {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : Z' = Z) (matrix_eq_zero_lem_168 : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst IsConvexMeasureExistsPred82
  subst matrix_eq_zero_lem_168
  rfl

private def schemesCurvesDef_476 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (schemesCurvesDef_400 T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem schemes_curves_eq_lem_726 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealDef_6 T j hj =
      mvpolyPolyDef_18 ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)) T.mult :=
  rfl

private theorem schemes_curves_eq_lem_1246 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealDef_294 T j hj =
      List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)] :=
  rfl

private theorem schemes_curves_eq_lem_2484 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (schemesCurvesDef_400 T j hj).boundary =
      List.map (fun D => D.comap (schemesCurvesDef_476 T j hj))
        (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)) :=
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_474 {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (matrix_eq_zero_lem_168 : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    idealIdealSchemeDef_24 f Z ^ m * J = (I.comap g).comap f := by
  have h1 : idealIdealSchemeDef_24 f Z = Z := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact schemes_curves_eq_of_ideal_scheme_lem_534 Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_534 I g hg]
    exact schemes_curves_eq_of_ideal_scheme_lem_534 I f hf
  rw [h1, h2]
  exact matrix_eq_zero_lem_168

private theorem supp_subset_of_ideal_lem_8 {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ IsIdealAbsIdealIffPred2 I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ IsIdealAbsIdealIffPred2 (I.comap g) m := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_534 I g hg]
  exact h

private theorem schemes_curves_eq_lem_1966 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealDef_6 T j hj = mvpolyPolyDef_18 T.ideal (idealDef_124 T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_534 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact schemes_curves_eq_of_ideal_scheme_lem_534 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)
      = idealDef_124 T j hj := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact schemes_curves_eq_of_ideal_scheme_lem_534 (idealDef_124 T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [schemes_curves_eq_lem_726, h1, h2]

private theorem schemes_curves_eq_lem_820 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal) :
    idealDef_124 T j hj ^ T.mult * idealDef_6 T j hj = T.ideal := by
  rw [schemes_curves_eq_lem_1966]
  exact schemes_curves_eq_of_ideal_scheme_lem_1084 T.ideal (idealDef_124 T j hj) T.mult hfac

private theorem schemes_curves_prop_lem_1054 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.Smooth T.schemesCurvesDef_52] [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal) :
    SchemesCurvesNs350 T.base T.schemesCurvesDef_52 (idealDef_6 T j hj) T.mult :=
  schemes_curves_prop_of_ideal_scheme_lem_516 T.base T.schemesCurvesDef_52 (idealDef_124 T j hj) T.ideal (idealDef_6 T j hj) T.mult
    (schemes_curves_eq_lem_820 T j hj hfac).symm h_step_hyp_30152 h_step_hyp_48842

private theorem schemes_curves_eq_of_ideal_lem_282 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t)
        T.schemesCurvesDef_52 :=
  rfl

private def schemesCurvesDef_198 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((schemesCurvesDef_400 T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (schemesCurvesDef_476 T j hj).base).obj (idealDef_124 T j hj).support.compl

private def schemesCurvesDef_866 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56) : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ schemesCurvesDef_198 T j hj

private theorem supp_iff_lem_12 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56) (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)) :
    x ∈ (schemesCurvesDef_866 T j hj s : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)) ↔
      (schemesCurvesDef_476 T j hj (s.isoZero.hom x)) ∉ ((idealDef_124 T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem closed_prop_of_supp_lem_4 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((idealDef_124 T j hj).support : Set ↥T.scheme))) :
    IsClosed ((schemesCurvesDef_866 T j hj s : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) := by
  have h1 : ((schemesCurvesDef_866 T j hj s : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(schemesCurvesDef_476 T j hj) ⁻¹'
          ((idealDef_124 T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem supp_subset_lem_50 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      ((schemesCurvesDef_866 T j hj s : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) := by
  intro x hx
  have h_step_hyp_39876 : T.ideal = idealDef_124 T j hj ^ T.mult * idealDef_6 T j hj :=
    (schemes_curves_eq_lem_820 T j hj hfac).symm
  have h1 : s.ideal 0 = ((schemesCurvesDef_400 T j hj).ideal).comap s.isoZero.hom := s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((schemesCurvesDef_400 T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 hx
  have h3 : schemesCurvesDef_476 T j hj (s.isoZero.hom x) ∈ ((idealDef_6 T j hj).support : Set _) :=
    (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 h2
  have hfin : (schemesCurvesDef_476 T j hj (s.isoZero.hom x))
      ∉ ((idealDef_124 T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact supp_prop_of_ideal_lem_4 (idealDef_124 T j hj) T.ideal
      (idealDef_6 T j hj) T.mult h_step_hyp_39876 h_step_hyp_30152 hmem h3
  exact (supp_iff_lem_12 T j hj s x).mpr hfin

private theorem schemes_curves_prop_lem_618 (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (h_step_hyp_35484 : SchemesCurvesNs108 T.schemesCurvesDef_52 T.boundary)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealDef_124 T j hj) T.boundary) :
    SchemesCurvesNs108 T.schemesCurvesDef_52 (idealDef_294 T j hj) := by
  have hE : SchemesCurvesNs108 T.schemesCurvesDef_52
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_826]
    exact h_step_hyp_35484
  have h_step_hyp_29334 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealDef_124 T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_826]
    exact h_step_hyp_59650
  have h := schemes_curves_prop_of_ideal_scheme_lem_112 T.schemesCurvesDef_52
    (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE h_step_hyp_29334
  rw [CategoryTheory.Category.id_comp] at h
  rw [schemes_curves_eq_lem_1246]
  exact h

private theorem schemes_curves_lt_lem_26 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (idealDef_294 T j hj).length := by
  rw [schemes_curves_eq_lem_1246, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem schemes_curves_eq_lem_3684 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealDef_294 T j hj =
      List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
          T.boundary ++
        [idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)] := by
  rw [schemes_curves_eq_lem_1246, schemes_curves_eq_of_ideal_scheme_lem_826]

private theorem schemes_curves_lt_lem_64 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
      (idealDef_124 T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem scheme_eq_lem_312 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    schemeDef_126 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hres hno hpr
        (schemesCurvesDef_866 T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (schemesCurvesDef_476 T j hj)) := by
  have e0 := schemes_curves_eq_lem_2118 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr
  rw [schemes_curves_eq_lem_2010]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)) g) e0

private theorem schemes_curves_eq_of_ideal_lem_280 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (D : T.scheme.IdealSheafData) :
    D.comap (schemeDef_126 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hres hno hpr
        (schemesCurvesDef_866 T j hj s) 0) =
      ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (scheme_eq_lem_312 hres hno T j hj s hpr)) ?_
  exact schemes_curves_eq_of_ideal_scheme_lem_926 (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)) s.isoZero.hom (schemesCurvesDef_476 T j hj) D

private theorem scheme_eq_lem_80 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_294 T j hj)[j]'(schemes_curves_lt_lem_26 T j hj) =
      Scheme.Hom.ker (schemeDef_126 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hres hno
        hpr (schemesCurvesDef_866 T j hj s) 0) := by
  have hL : (idealDef_294 T j hj)[j]'(schemes_curves_lt_lem_26 T j hj)
      = idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [schemes_curves_eq_lem_3684 T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (schemes_curves_lt_lem_64 T j hj), List.getElem_map]
  have hA : idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (schemesCurvesDef_198 T j hj)) (schemesCurvesDef_476 T j hj)) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_1100, supp_eq_of_ideal_scheme_lem_14]
    exact supp_scheme_eq_of_ideal_lem_2 (idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩)
      ((idealDef_124 T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have det_exists_lem_30 : Scheme.Hom.ker (schemeDef_126 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s
        hres hno hpr (schemesCurvesDef_866 T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (schemesCurvesDef_198 T j hj)) (schemesCurvesDef_476 T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (scheme_eq_lem_312 hres hno T j hj s hpr)) ?_
    exact scheme_eq_lem_328 s.isoZero (schemesCurvesDef_198 T j hj) (schemesCurvesDef_476 T j hj)
  rw [hL, hA]
  exact det_exists_lem_30.symm

private theorem schemes_curves_eq_lem_1522 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    idealIdealDef_16 (List.map (fun D => D.comap (schemeDef_126 T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hres hno hpr (schemesCurvesDef_866 T j hj s) 0))
        ((idealDef_294 T j hj).eraseIdx j)) =
      idealIdealDef_16 (List.map (fun D => D.comap (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (idealDef_294 T j hj).eraseIdx j
      = (List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
            (idealDef_124 T j hj)) T.boundary).eraseIdx j ++
        [idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj)] := by
    rw [schemes_curves_eq_lem_3684 T j hj,
      List.eraseIdx_append_of_lt_length (schemes_curves_lt_lem_64 T j hj)]
  have hlen : ((List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
      (idealDef_124 T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (schemes_curves_lt_lem_64 T j hj), List.length_map]
  have h_step_hyp_61534 : List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)
      = (List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
          (idealDef_124 T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (schemesCurvesDef_400 T j hj).boundary =
      List.map (fun D => D.comap (schemesCurvesDef_476 T j hj))
        ((List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
          (idealDef_124 T j hj)) T.boundary).eraseIdx j) := by
    rw [schemes_curves_eq_lem_2484, h_step_hyp_61534]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (schemesCurvesDef_476 T j hj))
        ((List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
          (idealDef_124 T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (schemesCurvesDef_400 T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have h_deg_ne_hyp : List.map (fun D => D.comap (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
          ((List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
            (idealDef_124 T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact schemes_curves_eq_of_ideal_scheme_lem_392 (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)) s.isoZero.hom
      (schemesCurvesDef_476 T j hj) _
  have h_mem_hyp_2526 : (((idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme)
        (idealDef_124 T j hj)).comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)) = ⊤ := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]
    exact (SchemesCurvesNs936.supp_mem_of_ideal_scheme_lem_16
      (((idealDef_124 T j hj).comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom)
      (schemesCurvesDef_866 T j hj s)).mpr
      (fun x hx hmem => ((supp_iff_lem_12 T j hj s x).mp hx)
        ((Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1
          ((Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).1 hmem)))
  have h_eq_hyp_9734 : (fun D : T.scheme.IdealSheafData =>
        D.comap (schemeDef_126 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hres hno hpr
          (schemesCurvesDef_866 T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s))) :=
    funext (fun D => schemes_curves_eq_of_ideal_lem_280 hres hno T j hj s hpr D)
  have key : idealIdealDef_16 (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
        ((idealDef_294 T j hj).eraseIdx j))
      = idealIdealDef_16 (List.map (fun D => D.comap (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
          ((idealDef_294 T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s)))
            ((List.map (idealIdealSchemeDef_4 (CategoryTheory.CategoryStruct.id T.scheme)
              (idealDef_124 T j hj)) T.boundary).eraseIdx j)
          ++ [(((idealIdealSchemeDef_24 (CategoryTheory.CategoryStruct.id T.scheme)
              (idealDef_124 T j hj)).comap (schemesCurvesDef_476 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (schemesCurvesDef_866 T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, schemes_curves_eq_of_ideal_scheme_lem_932 _ _ h_mem_hyp_2526]
    exact congrArg idealIdealDef_16 h_deg_ne_hyp.symm
  refine Eq.trans (congrArg (fun f => idealIdealDef_16
    (List.map f ((idealDef_294 T j hj).eraseIdx j))) h_eq_hyp_9734) ?_
  exact key

theorem schemes_curves_prop_of_ideal_lem_112 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j] = Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : idealIdealDef_16
        (List.map (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      idealIdealDef_16 (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact schemes_curves_prop_of_ideal_lem_16 hres hno T j hj I₀ E₀ s hpr U₀ h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 hcmp
  | succ n ih =>
      exact SchemesCurvesNs760.computable_eq_lem_30 (ih (Nat.le_of_succ_le ht)) h_step_hyp_48842 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem schemes_curves_prop_lem_1332 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_ne_hyp_400 : idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (h_step_hyp_21460 : (schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_13756 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (idealDef_124 T j hj).subschemeι T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealDef_124 T j hj) T.boundary)
    (h_step_hyp_11852 : ((idealDef_124 T j hj).support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult)
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((idealDef_124 T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)) ⊆
        (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
        SchemesCurvesNs350 T.base T.schemesCurvesDef_52 (idealDef_6 T j hj) T.mult) ∧
      (∀ [h_step_hyp_11744 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
         [h_finite_hyp_182 : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
         [h_step_hyp_54188 : CharZero T.base],
        ∀ t ≤ s.length,
          SchemesCurvesNs760 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, h_step_hyp_51266, h_step_hyp_35484⟩ := id hV
  refine ⟨schemesCurvesDef_866 T j hj s, closed_prop_of_supp_lem_4 T j hj s hopen,
    supp_subset_lem_50 T j hj s h_step_hyp_30152 hfac, ?_, ?_⟩
  · intro h_step_hyp_33328
    have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h_step_hyp_51266
    exact schemes_curves_prop_lem_1054 T h_step_hyp_30152 h_step_hyp_48842 j hj hfac
  · intro h_step_hyp_24084 h_step_hyp_33328 h_step_hyp_16034 t ht
    have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h_step_hyp_24084
    have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := h_step_hyp_33328
    have : CharZero T.base := h_step_hyp_16034
    exact schemes_curves_prop_of_ideal_lem_112 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr
      (schemesCurvesDef_866 T j hj s) (schemes_curves_prop_lem_1054 T h_step_hyp_30152 h_step_hyp_48842 j hj hfac) hm h_step_hyp_21460 hlift
      (closed_prop_of_supp_lem_4 T j hj s hopen) (supp_subset_lem_50 T j hj s h_step_hyp_30152 hfac)
      (schemes_curves_prop_lem_618 T j hj hb h_step_hyp_35484 h_step_hyp_59650) (schemes_curves_lt_lem_26 T j hj)
      (scheme_eq_lem_80 hres hno T j hj s hpr)
      (schemes_curves_eq_lem_1522 hres hno T j hj s hpr) t ht

theorem schemes_curves_prop_lem_1396 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealAbsDef_8
        T.ideal T.mult 1 =
      (idealDef_6 T j hj).comap
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
          s hpr).isoZero.hom := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, SchemesCurvesNs430.schemes_curves_eq_lem_3612,
    SchemesCurvesNs430.schemes_curves_eq_lem_4080, SchemesCurvesNs430.schemes_curves_eq_lem_108]
  exact (Scheme.IdealSheafData.comap_id (idealDef_6 T j hj)).symm

theorem schemes_curves_prop_lem_1374 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealAbsDef_24
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).isoZero.hom)
        (idealDef_294 T j hj) := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462, SchemesCurvesNs430.schemes_curves_eq_lem_3612,
    SchemesCurvesNs430.schemes_curves_eq_lem_4080, SchemesCurvesNs430.schemes_curves_eq_lem_108]
  exact (schemes_curves_eq_of_ideal_scheme_lem_826 (idealDef_294 T j hj)).symm

theorem schemes_curves_prop_lem_1080 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (h_step_hyp_21460 : (schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (idealDef_124 T j hj).subschemeι T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealDef_124 T j hj) T.boundary)
    (hsup : ((idealDef_124 T j hj).support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult)
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((idealDef_124 T j hj).support : Set ↥T.scheme))) :
    (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  obtain ⟨U₀, h_closed_hyp_44, h_supp_subset_hyp_28, h_step_hyp_29614, hinv⟩ :=
    schemes_curves_prop_lem_1332 hres hno hlift T hV h_step_hyp_30152 h_step_hyp_48842 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 s hpr polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, h_step_hyp_51266, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hft
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h_step_hyp_51266
  obtain ⟨h_step_hyp_23052, h_step_hyp_54544⟩ := hfac
  have h_eq_hyp_442 := schemes_curves_prop_lem_1396 hres hno T j hj hb s hpr
  have h_eq_hyp_6638 := schemes_curves_prop_lem_1374 hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).proj 0)
      T.schemesCurvesDef_52 = T.schemesCurvesDef_52 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_598]
    exact CategoryTheory.Category.id_comp T.schemesCurvesDef_52
  have hlen : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1514, schemes_curves_eq_of_ideal_lem_212]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨h_step_hyp_23052, ?_⟩
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_4080, SchemesCurvesNs430.schemes_curves_eq_lem_108,
          SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, SchemesCurvesNs430.schemes_curves_eq_lem_3612]
        exact schemes_curves_eq_of_ideal_scheme_lem_474 T.ideal (idealDef_124 T j hj) h_step_hyp_23052 T.mult h_step_hyp_54544 _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_2086, SchemesCurvesNs430.scheme_eq_lem_2,
          SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_854 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
            T.ideal (idealDef_6 T j hj) T.mult h_eq_hyp_442 n]
        exact (hinv (n + 1) hn).schemes_curves_prop_of_ideal_lem_354 n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_108, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130,
          SchemesCurvesNs430.schemes_curves_eq_lem_3612]
        exact supp_subset_of_ideal_lem_8 T.ideal (idealDef_124 T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemesCurvesNs430.scheme_eq_lem_2,
          SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_854 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
            T.ideal (idealDef_6 T j hj) T.mult h_eq_hyp_442 n]
        exact (hinv n (Nat.le_of_lt hn)).schemes_curves_prop_of_ideal_lem_322 h_step_hyp_29614 hm h_step_hyp_21460 h_closed_hyp_44
          h_supp_subset_hyp_28 hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact polynomial_rings_eq_of_mvpoly_poly_lem_560
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemesCurvesNs430.scheme_eq_lem_2, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_726]
        exact schemes_curves_prop_of_ideal_lem_348 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have polynomial_rings_eq_lem_496 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealAbsDef_24
            T.boundary 0 = T.boundary := by
          rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462, SchemesCurvesNs430.schemes_curves_eq_lem_3612]
          exact schemes_curves_eq_of_ideal_scheme_lem_826 T.boundary
        rw [h0, polynomial_rings_eq_lem_496]
        exact h_step_hyp_59650
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).schemes_curves_prop_of_ideal_lem_80 hlift hm h_step_hyp_21460 h_closed_hyp_44 h_supp_subset_hyp_28 hn
        rw [schemes_curves_eq_of_ideal_lem_282] at h4
        rw [SchemesCurvesNs430.scheme_eq_lem_2, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_726,
          SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_342 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
            T.boundary (idealDef_294 T j hj) h_eq_hyp_6638 n]
        exact h4

theorem schemes_curves_prop_lem_1160 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (h_step_hyp_21460 : (schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (idealDef_124 T j hj).subschemeι T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealDef_124 T j hj) T.boundary)
    (hsup : ((idealDef_124 T j hj).support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult)
    (hfac : ∃ J, idealDef_124 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((idealDef_124 T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
              (idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult (t + 1)).comap
        (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    schemes_curves_prop_lem_1332 hres hno hlift T hV h_step_hyp_30152 h_step_hyp_48842 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 s hpr polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, h_step_hyp_51266, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hft
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h_step_hyp_51266
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_854 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
      T.ideal (idealDef_6 T j hj) T.mult
      (schemes_curves_prop_lem_1396 hres hno T j hj hb s hpr) t]
  exact (hinv t ht).schemes_curves_prop_of_ideal_lem_36 ht

end SchemesCurvesNs70

end SchemesCurvesNs936

end
