import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal16
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart12
import Reductions.SchemesCurves.SchemesCurvesNs936GoingUpSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936AbsLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_iff_of_ideal_scheme_lem {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem schemes_curves_eq_of_ideal_scheme_lem_356 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    idealIdealDef_16 (D :: E) = idealIdealDef_16 E := by
  subst h
  simp [idealIdealDef_16]

private theorem schemes_curves_prop_of_ideal_scheme_lem_482 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    idealIdealDef_16 (D :: E) = D :: idealIdealDef_16 E := by
  simp [idealIdealDef_16, h]

theorem schemes_curves_eq_of_ideal_scheme_lem_268 {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    idealIdealDef_16 (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (idealIdealDef_16 E) := by
  induction E with
  | nil => simp [idealIdealDef_16]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (schemes_curves_iff_of_ideal_scheme_lem e D).mpr h
      simp only [List.map_cons, schemes_curves_eq_of_ideal_scheme_lem_356 h,
        schemes_curves_eq_of_ideal_scheme_lem_356 h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((schemes_curves_iff_of_ideal_scheme_lem e D).mp hc)
      simp only [List.map_cons, schemes_curves_prop_of_ideal_scheme_lem_482 h,
        schemes_curves_prop_of_ideal_scheme_lem_482 h', ih]

private theorem schemes_curves_eq_of_ideal_scheme_lem_92 {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    idealIdealDef_16 (A ++ B) = idealIdealDef_16 A ++ idealIdealDef_16 B := by
  simp only [idealIdealDef_16, List.filter_append]

private theorem schemes_curves_eq_of_ideal_scheme_lem_472 {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : idealIdealDef_16 L = idealIdealDef_16 L') :
    idealIdealDef_16 (a :: L) = idealIdealDef_16 (a :: L') := by
  by_cases ha : a = ⊤
  · rw [schemes_curves_eq_of_ideal_scheme_lem_356 ha L, schemes_curves_eq_of_ideal_scheme_lem_356 ha L']
    exact h
  · rw [schemes_curves_prop_of_ideal_scheme_lem_482 ha L, schemes_curves_prop_of_ideal_scheme_lem_482 ha L', h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_690 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    idealIdealDef_16 (List.map f E) = idealIdealDef_16 (List.map f (idealIdealDef_16 E)) := by
  induction E with
  | nil => simp [idealIdealDef_16]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : idealIdealDef_16 (a :: E) = idealIdealDef_16 E := schemes_curves_eq_of_ideal_scheme_lem_356 ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : idealIdealDef_16 (List.map f (a :: E)) = idealIdealDef_16 (List.map f E) := by
        rw [List.map_cons]
        exact schemes_curves_eq_of_ideal_scheme_lem_356 h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : idealIdealDef_16 (a :: E) = a :: idealIdealDef_16 E := schemes_curves_prop_of_ideal_scheme_lem_482 ha E
      rw [h1]
      simp only [List.map_cons]
      exact schemes_curves_eq_of_ideal_scheme_lem_472 (f a) ih

theorem schemes_curves_eq_of_ideal_scheme_lem_400 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : idealIdealDef_16 E = idealIdealDef_16 E') :
    idealIdealDef_16 (List.map f E ++ [D]) = idealIdealDef_16 (List.map f E' ++ [D]) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_92 (List.map f E) [D], schemes_curves_eq_of_ideal_scheme_lem_92 (List.map f E') [D],
    schemes_curves_eq_of_ideal_scheme_lem_690 f hf E, schemes_curves_eq_of_ideal_scheme_lem_690 f hf E', h]

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_closed_lem_34 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toSchemesCurvesNs174.length := ht
  have hc := schemes_curves_eq_of_closed_supp_lem_14 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, scheme_eq_of_ideal_lem_4]
  exact Scheme.Hom.le_ker_comp _ _

structure SchemesCurvesNs760 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) : Prop where
  prop_fld_694 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
  prop_fld_948 : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).length
  val_le_of_poly_coeff_lem : ∀ [h_finite_hyp_182 : AlgebraicGeometry.LocallyOfFiniteType
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) ≤
        ⨆ l ≤ n, idealAbsDef_16 T.base
          (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
  val_fld_3246 :
    idealIdealDef_16 (List.map (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)) =
      idealIdealDef_16 (List.map (fun D => D.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  val_fld_2922 : SchemesCurvesNs108 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)
  val_fld_6688 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)[j]'prop_fld_948 =
      Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)
  schemes_curves_prop_lem_534 :
    AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)

namespace SchemesCurvesNs760

theorem schemes_curves_prop_of_ideal_lem_354 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.prop_fld_694 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 i =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i :=
    schemes_curves_prop_of_ideal_lem_292 hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem schemes_curves_eq_of_ideal_scheme_lem_536 {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_prop_of_ideal_scheme_lem_36 {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (core_arithmetic_mem_lem_790 : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c idealSubmoduleDef : A'.IdealSheafData) (h_ideal_hyp_154 : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ core_arithmetic_mem_lem_790)
    (prop_fld_860 : C.comap core_arithmetic_mem_lem_790 = c)
    (h_le_hyp_6356 : J.comap core_arithmetic_mem_lem_790 = idealSubmoduleDef)
    (deriv_coeff_nat_deg_le_lem_6 : idealIdealSchemeDef_24 π C ^ m * J' = J.comap π)
    (hsucc : idealIdealSchemeDef_24 ρ c ^ m * h_ideal_hyp_154 = idealSubmoduleDef.comap ρ)
    (h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 ρ c)) :
    J'.comap ιB = h_ideal_hyp_154 := by
  have h_step_hyp_41356 : (idealIdealSchemeDef_24 π C).comap ιB = idealIdealSchemeDef_24 ρ c := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, prop_fld_860]
  have h_eq_hyp_322 : idealIdealSchemeDef_24 ρ c ^ m * J'.comap ιB = idealIdealSchemeDef_24 ρ c ^ m * h_ideal_hyp_154 := by
    rw [hsucc, ← h_step_hyp_41356, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502,
      deriv_coeff_nat_deg_le_lem_6, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, h_le_hyp_6356]
  exact (h_step_hyp_53988.pow m).schemes_curves_eq_of_ideal_lem_188 h_eq_hyp_322

private theorem schemes_curves_exists_of_ideal_lem_26
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.schemesCurvesDef_52 0 = s.isoZero.hom := by
        rw [← SchemesCurvesNs430.abs_eq_lem_490 s.toSchemesCurvesNs174 0, SchemesCurvesNs430.schemes_curves_eq_lem_10,
          SchemesCurvesNs430.schemes_curves_eq_lem_3472]
      have hsq := (schemes_curves_eq_lem_394 hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ schemesCurvesDef_640 T j hj I₀ E₀) hs0)
      have hb := schemes_curves_eq_of_ideal_scheme_lem_536 (idealDef_80 hres hno T j hj I₀ E₀ s hpr 0)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (schemesCurvesDef_640 T j hj I₀ E₀) I₀ hsq
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_10] at hb
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
      exact hb.trans s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48.symm
  | succ t ih =>
      intro ht log_height_le_lem_26
      have h_lt_hyp_1672 : t < s.length := Nat.lt_of_succ_le ht
      have h_le_hyp_6356 := ih (Nat.le_of_lt h_lt_hyp_1672) (fun i hi => log_height_le_lem_26 i (Nat.lt_succ_of_lt hi))
      have := closed_prop_of_ideal_lem hres hno T j hj I₀ E₀ s hpr t
      have prop_fld_860 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).comap
            (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [schemes_curves_eq_of_ideal_lem_422]
        exact schemes_curves_eq_of_ideal_closed_lem_22 _ _
      have deriv_coeff_nat_deg_le_lem_6 : idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1) =
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) :=
        SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 (idealDef_220 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (log_height_le_lem_26 t (Nat.lt_succ_self t))
      have val_fld_2040 : SchemesCurvesNs742 (s.schemesCurvesDef_78 t) (s.center t) :=
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.prop_fld_1030 t
          (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]; exact h_lt_hyp_1672)
      exact schemes_curves_prop_of_ideal_scheme_lem_36 T.mult ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.schemesCurvesDef_78 t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t) prop_fld_860 h_le_hyp_6356 deriv_coeff_nat_deg_le_lem_6
        (s.prop_fld_1732 t h_lt_hyp_1672) (schemes_curves_prop_of_ideal_scheme_lem_522 val_fld_2040)

theorem schemes_curves_prop_of_ideal_lem_36 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  schemes_curves_exists_of_ideal_lem_26 hres hno T j hj I₀ E₀ s hpr t ht hinv.schemes_curves_prop_of_ideal_lem_354

theorem schemes_curves_prop_of_ideal_lem_228 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toSchemesCurvesNs174.IsAbsEqPred4 t).IdealSheafData =>
      I.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
    (schemes_curves_prop_of_ideal_lem_36 hinv ht)

theorem schemes_curves_prop_of_ideal_lem_322 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) :
    (↑((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      IsIdealAbsIdealIffPred2 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) T.mult := by
  have ht' : t < s.toSchemesCurvesNs174.length := ht
  have h_norm_le_hyp_118 : t ≤ s.length := le_of_lt ht
  have h_lt_hyp_344 : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.schemes_curves_prop_lem_534
  have : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_prop_lem_36 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [schemes_curves_eq_lem_710 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact schemes_curves_prop_lem_792 T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.val_le_of_poly_coeff_lem (T.mult - 1) (Nat.sub_lt h_lt_hyp_344 Nat.one_pos)
  have h_step_hyp_11822 : ∀ l < T.mult,
      idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hl t h_norm_le_hyp_118
      (hinv.schemes_curves_prop_of_ideal_lem_354) (hinv.prop_fld_694 l (le_of_lt hl))
  have hc : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t =
      idealSchemeIdealDef_14 (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) :=
    schemes_curves_eq_of_closed_supp_lem_14 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have h_eq_hyp_322 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι :=
    schemes_curves_prop_of_ideal_lem_228 hinv h_norm_le_hyp_118
  intro x hx
  rw [hc, supp_eq_of_ideal_closed_lem] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ IsIdealAbsIdealIffPred2 ((s.ideal t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    supp_subset_lem_46 T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ IsIdealAbsIdealIffPred2
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [h_eq_hyp_322]
    exact hy1
  exact schemes_curves_mem_of_ideal_lem_72 T.base
    (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
    (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t)
    (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) hdom h_step_hyp_11822 y hy2

private theorem scheme_eq_of_closed_lem_26 {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← scheme_eq_of_closed_lem_30 g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1118 {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    idealSchemeIdealDef_14 (e.hom ≫ f) C = idealSchemeIdealDef_14 f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have det_exists_lem_30 : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← scheme_eq_of_ideal_lem_4]
    exact schemes_curves_eq_of_ideal_scheme_lem_860 e C
  rw [scheme_eq_of_ideal_lem_4, scheme_eq_of_ideal_lem_4, ← Category.assoc,
    scheme_eq_of_closed_lem_26 (C.subschemeι ≫ e.hom) f, det_exists_lem_30]

theorem schemes_curves_prop_of_ideal_lem_160 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : IdealSchemeStruct20.{u}) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) :
    SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) := by
  have ht' : t < s.toSchemesCurvesNs174.length := ht
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.schemes_curves_prop_lem_534
  have hci : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_prop_lem_36 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(schemeClosedSchemeDef (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      scheme_eq_of_closed_lem_12 (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have h_step_hyp_31298 : SchemesCurvesNs108 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) := by
    have h1 := schemes_curves_prop_of_ideal_scheme_lem_372 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) j hinv.prop_fld_948 hinv.val_fld_2922
    rwa [schemes_curves_prop_lem_928 _ _ hinv.prop_fld_948, hinv.val_fld_6688] at h1
  have h_step_hyp_10840 : SchemesCurvesBaseNs2
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)) := by
    rw [schemes_curves_eq_lem_710 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact schemes_curves_prop_of_ideal_lem_388 _ _ _ _ hinv.val_fld_3246.symm
      (schemes_curves_eq_lem_1210 T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have h_step_hyp_23178 : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have h_card_le_hyp_212 : SchemesCurvesBaseNs2
      ((Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)) := by
    have h2 := schemes_curves_eq_of_ideal_scheme_lem_300
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)) h_step_hyp_10840
    rw [← hq, ← h_step_hyp_23178]
    exact h2
  have h_eq_hyp_1326 := hlift T.base ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t)
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) h_step_hyp_31298
      (((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι).comap e.inv) h_card_le_hyp_212
  have h_step_hyp_6472 := schemes_curves_eq_of_ideal_scheme_lem_1118 e
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at h_step_hyp_6472
  rw [← h_step_hyp_6472, ← schemes_curves_eq_of_closed_supp_lem_14 T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at h_eq_hyp_1326
  exact h_eq_hyp_1326

theorem schemes_curves_prop_of_ideal_lem_80 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : IdealSchemeStruct20.{u}) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) :
    SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) := by
  refine schemes_curves_prop_of_ideal_scheme_lem_548 _ _ _ j hinv.prop_fld_948 ?_
  rw [schemes_curves_prop_lem_928 _ j hinv.prop_fld_948, hinv.val_fld_6688]
  exact schemes_curves_prop_of_ideal_lem_160 hinv hlift hm hV hU hsupp ht

theorem schemes_curves_prop_of_ideal_lem_86
    {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have h_step_hyp_30736 : AlgebraicGeometry.IsNoetherian
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.schemes_curves_prop_lem_534
    have h_norm_le_hyp_118 : t ≤ s.length := le_of_lt ht
    have deriv_coeff_nat_deg_le_lem_6 : idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t ^ (T.mult - l) :=
      schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hlm t h_norm_le_hyp_118
        hinv.schemes_curves_prop_of_ideal_lem_354 (hinv.prop_fld_694 l hl)
    have hcs := schemes_curves_subset_of_ideal_scheme_lem_8 T.base
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) l T.mult hlm deriv_coeff_nat_deg_le_lem_6
    have hsub := schemes_curves_prop_of_ideal_lem_322 hinv h_step_hyp_48842 hm hV hU hsupp ht
    have hle : idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      schemes_curves_le_of_ideal_supp_lem_8 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)
        (schemes_curves_prop_of_ideal_lem_80 hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := ideal_eq_lem_192
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).prop_fld_1030 t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem schemes_curves_prop_of_ideal_lem_386 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.schemes_curves_prop_lem_534
  refine schemes_curves_le_of_ideal_supp_lem_8 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
    (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)
    (schemes_curves_prop_of_ideal_lem_80 hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have h_norm_le_hyp_118 : t ≤ s.length := le_of_lt ht
    have deriv_coeff_nat_deg_le_lem_6 : idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t ^ (T.mult - l) :=
      schemes_curves_prop_of_ideal_lem_98 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 l hlm t h_norm_le_hyp_118
        hinv.schemes_curves_prop_of_ideal_lem_354 (hinv.prop_fld_694 l hl)
    have hcs := schemes_curves_subset_of_ideal_scheme_lem_8 T.base
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t) l T.mult hlm deriv_coeff_nat_deg_le_lem_6
    have hsub := schemes_curves_prop_of_ideal_lem_322 hinv h_step_hyp_48842 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, ideal_supp_iff_lem_2]
    exact Set.subset_univ _

end SchemesCurvesNs760

theorem schemes_curves_prop_of_ideal_lem_16 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j]'h_le_hyp_9772 = Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : idealIdealDef_16 (List.map
          (fun D => D.comap (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        idealIdealDef_16 (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have h_step_hyp_51266 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := inferInstance
  have h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := inferInstance
  have hps : schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0 = T.schemesCurvesDef_52 :=
    schemes_curves_eq_of_ideal_lem_290 hres hno T j hj I₀ E₀ s hpr
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0 = E₀ :=
    schemes_curves_eq_of_ideal_lem_464 hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ 0).length := by
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]; exact h_le_hyp_9772
  have core_arithmetic_exists_lem_828 : idealAbsDef_28 T.base T.schemesCurvesDef_52 0 I₀ = I₀ := by
    have h1 := schemes_curves_eq_of_ideal_lem_392 T.base T.schemesCurvesDef_52 I₀ 1
    have h2 := ideal_eq_lem_126 T.base T.schemesCurvesDef_52 I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have h_eq_hyp_5294 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0 = I₀ := by
    have e1 := schemes_curves_prop_of_ideal_lem_292 hres hno T j hj I₀ E₀ s hpr 0
    have e2 := schemes_curves_prop_of_ideal_lem_398 hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, core_arithmetic_exists_lem_828] at e1
    exact e1.symm
  refine
    { prop_fld_694 := ?_
      prop_fld_948 := hidx
      val_le_of_poly_coeff_lem := ?_
      val_fld_3246 := ?_
      val_fld_2922 := ?_
      val_fld_6688 := ?_
      schemes_curves_prop_lem_534 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro h_step_hyp_33328 n _
    have h_integral_hyp_50 := @schemes_curves_eq_of_ideal_scheme_lem_1106 T.base _ _
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0) T.schemesCurvesDef_52 h_step_hyp_33328 h_finite_hyp_58 hps n I₀
    have key : idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr 0) n
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0) =
        idealDef_296 hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [h_eq_hyp_5294]
      exact h_integral_hyp_50.trans (schemes_curves_prop_of_ideal_lem_398 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, schemes_curves_eq_of_ideal_scheme_lem_418]
  · rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    exact hcmp
  · rw [hps, supp_coeff_le_of_mvpoly_poly_lem_80]
    exact h_step_hyp_40588
  · revert hidx
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    intro h
    exact h_eq_hyp_5016
  · rw [hps]
    exact h_step_hyp_51266

end SchemesCurvesNs70

end SchemesCurvesNs936

end
