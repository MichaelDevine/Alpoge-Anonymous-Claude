import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs634 (k : Type u) [Field k] where
  matrix_linear_exists_of_lin_indep_matrix_lem : Scheme.{u}
  ideal : matrix_linear_exists_of_lin_indep_matrix_lem.IdealSheafData
  boundary : List matrix_linear_exists_of_lin_indep_matrix_lem.IdealSheafData
  schemesCurvesDef_52 : matrix_linear_exists_of_lin_indep_matrix_lem ⟶ Spec (CommRingCat.of k)
  center : matrix_linear_exists_of_lin_indep_matrix_lem.IdealSheafData

private theorem schemes_curves_eq_of_ideal_scheme_lem_764 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace SchemesCurvesNs634

variable {k : Type u} [Field k]

def convex_measure_le_lem_14 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) : SchemesCurvesNs634 k where
  matrix_linear_exists_of_lin_indep_matrix_lem := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  schemesCurvesDef_52 := e.hom ≫ D.schemesCurvesDef_52
  center := D.center.comap e.hom

@[simp]
theorem schemes_curves_eq_of_scheme_lem_124 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).matrix_linear_exists_of_lin_indep_matrix_lem = A := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_1084 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_840 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_728 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).schemesCurvesDef_52 = e.hom ≫ D.schemesCurvesDef_52 := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_302 (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).center = D.center.comap e.hom := rfl

private theorem abs_eventually_lem {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (SchemesCurvesNs634.mk A I B f C : SchemesCurvesNs634 K) = SchemesCurvesNs634.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem schemes_curves_eq_lem_1726 (D : SchemesCurvesNs634 k) : D.convex_measure_le_lem_14 (Iso.refl D.matrix_linear_exists_of_lin_indep_matrix_lem) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact abs_eventually_lem _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end SchemesCurvesNs634

def IsIdealSchemeEqPred2 {k : Type u} [Field k] (P : SchemesCurvesNs634.{u} k → Prop) : Prop :=
  ∀ (D : SchemesCurvesNs634.{u} k) (A : Scheme.{u}) (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem), P D → P (D.convex_measure_le_lem_14 e)

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def log_exp_le_of_norm_lem_12 (s : SchemesCurvesDataNs p I m E) (i : ℕ) : SchemesCurvesNs634.{u} k where
  matrix_linear_exists_of_lin_indep_matrix_lem := s.toSchemesCurvesNs430.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  schemesCurvesDef_52 := s.proj i ≫ p
  center := s.toSchemesCurvesNs430.center i

@[simp]
theorem schemes_curves_eq_lem_3350 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).matrix_linear_exists_of_lin_indep_matrix_lem = s.toSchemesCurvesNs430.obj i := rfl

@[simp]
theorem schemes_curves_eq_lem_1936 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).ideal = s.ideal i := rfl

@[simp]
theorem schemes_curves_eq_lem_194 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).boundary = s.boundary i := rfl

@[simp]
theorem schemes_curves_eq_lem_3980 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).schemesCurvesDef_52 = s.proj i ≫ p := rfl

@[simp]
theorem schemes_curves_eq_lem_4070 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).center = s.toSchemesCurvesNs430.center i := rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_834 {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : SchemesCurvesDataNs q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toSchemesCurvesNs430.obj a) (h2 : Z = d.toSchemesCurvesNs430.obj b) :
    (d.log_exp_le_of_norm_lem_12 a).convex_measure_le_lem_14 (eqToIso h1) = (d.log_exp_le_of_norm_lem_12 b).convex_measure_le_lem_14 (eqToIso h2) := by
  subst hab
  rfl

variable (s : SchemesCurvesDataNs p I m E)
  (t : SchemesCurvesDataNs (s.proj s.toSchemesCurvesNs430.length ≫ p) (s.ideal s.toSchemesCurvesNs430.length) m
    (s.boundary s.toSchemesCurvesNs430.length))

theorem schemes_curves_eq_lem_3338 (hinv : IdealSchemeStruct56.{u}) {i : ℕ} (h : i < s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 i =
      (s.log_exp_le_of_norm_lem_12 i).convex_measure_le_lem_14 (eqToIso (schemes_curves_eq_lem_2416 s t (le_of_lt h))) := by
  have hle : i ≤ s.toSchemesCurvesNs430.length := le_of_lt h
  have h1 : s.IsIdealLePred6 t i =
      (s.ideal i).comap (eqToHom (schemes_curves_eq_lem_2416 s t hle)) :=
    schemes_curves_eq_lem_1996 s t hle
  have h2 : s.IsIdealLePred4 t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (schemes_curves_eq_lem_2416 s t hle))) :=
    schemes_curves_eq_lem_1628 s t hle
  have h3 : s.IsSchemesCurvesLePred32 t i ≫ p =
      eqToHom (schemes_curves_eq_lem_2416 s t hle) ≫ (s.proj i ≫ p) := by
    rw [schemes_curves_eq_lem_306 s t hle, Category.assoc]
  have h4 : (s.schemesCurvesDef_854 t).center i =
      (s.toSchemesCurvesNs430.center i).comap (eqToHom (schemes_curves_eq_lem_2416 s t hle)) :=
    schemes_curves_eq_lem_1248 s t h
  exact SchemesCurvesNs634.abs_eventually_lem _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem schemes_curves_eq_lem_3968 (hinv : IdealSchemeStruct56.{u}) :
    (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 s.toSchemesCurvesNs430.length =
      ((t.log_exp_le_of_norm_lem_12 0).convex_measure_le_lem_14 t.toSchemesCurvesNs430.isoZero.symm).convex_measure_le_lem_14
        (eqToIso (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))) := by
  have h1 : s.IsIdealLePred6 t s.toSchemesCurvesNs430.length =
      ((t.ideal 0).comap t.toSchemesCurvesNs430.isoZero.inv).comap
        (eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))) := by
    rw [schemes_curves_eq_lem_1996 s t (le_refl s.toSchemesCurvesNs430.length), t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, schemes_curves_eq_of_ideal_scheme_lem_764]
  have h2 : s.IsIdealLePred4 t s.toSchemesCurvesNs430.length =
      ((t.boundary 0).map (fun J => J.comap t.toSchemesCurvesNs430.isoZero.inv)).map
        (fun J => J.comap (eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length)))) := by
    rw [schemes_curves_eq_lem_1628 s t (le_refl s.toSchemesCurvesNs430.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, schemes_curves_eq_of_ideal_scheme_lem_764]
  have h3 : s.IsSchemesCurvesLePred32 t s.toSchemesCurvesNs430.length ≫ p =
      eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length)) ≫
        (t.toSchemesCurvesNs430.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toSchemesCurvesNs430.length ≫ p))) := by
    rw [schemes_curves_eq_lem_306 s t (le_refl s.toSchemesCurvesNs430.length), t.proj_zero]
    simp
  have h4 : (s.schemesCurvesDef_854 t).center s.toSchemesCurvesNs430.length =
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv).comap
        (eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))) :=
    schemes_curves_eq_lem_3292 s t
  exact SchemesCurvesNs634.abs_eventually_lem _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem schemes_curves_eq_lem_2470 (hinv : IdealSchemeStruct56.{u}) {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 i =
      (t.log_exp_le_of_norm_lem_12 (i - s.toSchemesCurvesNs430.length)).convex_measure_le_lem_14
        (eqToIso (schemes_curves_eq_lem_2308 s t h)) := by
  have h1 : s.IsIdealLePred6 t i =
      (t.ideal (i - s.toSchemesCurvesNs430.length)).comap (eqToHom (schemes_curves_eq_lem_2308 s t h)) :=
    schemes_curves_eq_lem_3022 s t h
  have h2 : s.IsIdealLePred4 t i =
      (t.boundary (i - s.toSchemesCurvesNs430.length)).map
        (fun J => J.comap (eqToHom (schemes_curves_eq_lem_2308 s t h))) :=
    schemes_curves_eq_lem_1050 s t h
  have h3 : s.IsSchemesCurvesLePred32 t i ≫ p =
      eqToHom (schemes_curves_eq_lem_2308 s t h) ≫
        (t.proj (i - s.toSchemesCurvesNs430.length) ≫ (s.proj s.toSchemesCurvesNs430.length ≫ p)) := by
    rw [schemes_curves_eq_lem_376 s t h]
    simp only [Category.assoc]
  have h4 : (s.schemesCurvesDef_854 t).center i =
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length)).comap
        (eqToHom (schemes_curves_eq_lem_2308 s t h)) :=
    schemes_curves_eq_lem_1592 s t h
  exact SchemesCurvesNs634.abs_eventually_lem _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem schemes_curves_eq_lem_3490 (hinv : IdealSchemeStruct56.{u}) (h : 0 < t.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 ((s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.length) =
      (t.log_exp_le_of_norm_lem_12 t.toSchemesCurvesNs430.length).convex_measure_le_lem_14
        (eqToIso (schemes_curves_eq_lem_1520 s t h)) := by
  have hgt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := by omega
  have key : (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      (t.log_exp_le_of_norm_lem_12 t.toSchemesCurvesNs430.length).convex_measure_le_lem_14
        (eqToIso (schemes_curves_eq_lem_1520 s t h)) := by
    rw [schemes_curves_eq_lem_2470 s t hinv hgt]
    exact schemes_curves_eq_of_ideal_scheme_lem_834 t (by omega) _ _
  exact key

theorem schemes_curves_prop_lem_182 (hinv : IdealSchemeStruct56.{u}) (P : SchemesCurvesNs634.{u} k → Prop)
    (hP : IsIdealSchemeEqPred2 P)
    (hs : ∀ i < s.toSchemesCurvesNs430.length, P (s.log_exp_le_of_norm_lem_12 i))
    (ht : ∀ i < t.toSchemesCurvesNs430.length, P (t.log_exp_le_of_norm_lem_12 i))
    (i : ℕ) (hi : i < (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.length) :
    P ((s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 i) := by
  have hN : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with hlt | heq | hgt
  · rw [schemes_curves_eq_lem_3338 s t hinv hlt]
    exact hP (s.log_exp_le_of_norm_lem_12 i) _ _ (hs i hlt)
  · subst heq
    rw [schemes_curves_eq_lem_3968 s t hinv]
    exact hP _ _ _ (hP (t.log_exp_le_of_norm_lem_12 0) _ _ (ht 0 (by omega)))
  · rw [schemes_curves_eq_lem_2470 s t hinv hgt]
    exact hP (t.log_exp_le_of_norm_lem_12 (i - s.toSchemesCurvesNs430.length)) _ _
      (ht (i - s.toSchemesCurvesNs430.length) (by omega))

end SchemesCurvesDataNs

end SchemesCurvesNs936

end
