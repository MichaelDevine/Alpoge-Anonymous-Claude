import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppExists
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def schemeClosedSchemeDef {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem scheme_eq_of_closed_lem_30 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (schemeClosedSchemeDef f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem scheme_eq_of_closed_lem_12 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (schemeClosedSchemeDef f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← scheme_eq_of_closed_lem_30 f, Iso.inv_hom_id_assoc]

namespace SchemesCurvesNs932

def schemeDef_36 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  schemesCurvesDef_52 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem schemes_curves_eq_of_scheme_lem_268 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).base = T.base := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_408 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).scheme = Y := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_958 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).mult = T.mult := rfl

theorem schemes_curves_eq_of_scheme_lem_912 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).schemesCurvesDef_52 = q := rfl

theorem schemes_curves_eq_of_scheme_lem_952 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).ideal = T.ideal.comap h := rfl

theorem schemes_curves_eq_of_scheme_lem_1166 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def injDef (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    SchemesCurvesNs932.{u} where
  base := L
  scheme := pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)
  schemesCurvesDef_52 := pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)
  ideal := T.ideal.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))

@[simp] theorem schemes_curves_eq_lem_3222 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.injDef L f).base = L := rfl

@[simp] theorem schemes_curves_eq_lem_1896 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.injDef L f).mult = T.mult := rfl

theorem schemes_curves_eq_lem_1724 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).scheme = pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) := rfl

theorem schemes_curves_eq_lem_2878 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).schemesCurvesDef_52 = pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) := rfl

theorem schemes_curves_eq_lem_98 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).ideal =
      T.ideal.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := rfl

theorem schemes_curves_eq_lem_1090 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) := rfl

def subst (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  schemesCurvesDef_52 := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_382 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_974 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_872 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_762 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).schemesCurvesDef_52 = q := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_38 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_558 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def idealDef_138 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  schemesCurvesDef_52 := T.schemesCurvesDef_52
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem schemes_curves_eq_of_ideal_lem_424 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).base = T.base := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_532 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).scheme = T.scheme := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_434 (T : SchemesCurvesNs932.{u})
    (E : List T.scheme.IdealSheafData) : (T.idealDef_138 E).schemesCurvesDef_52 = T.schemesCurvesDef_52 := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_172 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).ideal = T.ideal := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_408 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).mult = T.mult := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_486 (T : SchemesCurvesNs932.{u})
    (E : List T.scheme.IdealSheafData) : (T.idealDef_138 E).boundary = E := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_62 (T : SchemesCurvesNs932.{u}) (E : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).dim = T.dim := rfl

@[simp] theorem schemes_curves_eq_lem_3952 (T : SchemesCurvesNs932.{u}) :
    T.idealDef_138 T.boundary = T := rfl

def idealSchemeIdealDef {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def SchemesCurvesNs256 {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  idealSchemeIdealDef E = idealSchemeIdealDef E'

theorem schemes_curves_iff_of_ideal_scheme_lem_14 {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    SchemesCurvesNs256 E E' ↔ idealSchemeIdealDef E = idealSchemeIdealDef E' := Iff.rfl

theorem SchemesCurvesNs256.core_arithmetic_eq_lem_114 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    SchemesCurvesNs256 E E := rfl

theorem SchemesCurvesNs256.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs256 E E') : SchemesCurvesNs256 E' E := Eq.symm h

theorem SchemesCurvesNs256.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : SchemesCurvesNs256 E E') (h' : SchemesCurvesNs256 E' E'') : SchemesCurvesNs256 E E'' := Eq.trans h h'

theorem schemes_curves_eq_of_ideal_scheme_lem_906 {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    idealSchemeIdealDef (A ++ B) = idealSchemeIdealDef A ++ idealSchemeIdealDef B := by
  simp [idealSchemeIdealDef, List.filter_append]

theorem SchemesCurvesNs256.computable_eq_lem_22 {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : SchemesCurvesNs256 L₁ L₁') (h₂ : SchemesCurvesNs256 L₂ L₂') :
    SchemesCurvesNs256 (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : idealSchemeIdealDef L₁ = idealSchemeIdealDef L₁' := h₁
  have e₂ : idealSchemeIdealDef L₂ = idealSchemeIdealDef L₂' := h₂
  show idealSchemeIdealDef (L₁ ++ L₂) = idealSchemeIdealDef (L₁' ++ L₂')
  rw [schemes_curves_eq_of_ideal_scheme_lem_906, schemes_curves_eq_of_ideal_scheme_lem_906, e₁, e₂]

private theorem schemes_curves_eq_of_ideal_scheme_lem_972 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    idealSchemeIdealDef ((idealSchemeIdealDef L).map f) = idealSchemeIdealDef (L.map f) := by
  have h_step_hyp_59150 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, idealSchemeIdealDef (a :: M) = idealSchemeIdealDef M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [idealSchemeIdealDef, hb]
  have h_step_hyp_48170 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, idealSchemeIdealDef (a :: M) = a :: idealSchemeIdealDef M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [idealSchemeIdealDef, hb]
  induction L with
  | nil => simp [idealSchemeIdealDef]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have matrix_eq_lem_2288 : f a = ⊤ := by rw [ha]; exact hf
      rw [h_step_hyp_59150 ha L, List.map_cons, h_step_hyp_59150 matrix_eq_lem_2288 (L.map f), ih]
    · by_cases matrix_eq_lem_2288 : f a = ⊤
      · rw [h_step_hyp_48170 ha L, List.map_cons, List.map_cons,
          h_step_hyp_59150 matrix_eq_lem_2288 ((idealSchemeIdealDef L).map f), h_step_hyp_59150 matrix_eq_lem_2288 (L.map f), ih]
      · rw [h_step_hyp_48170 ha L, List.map_cons, List.map_cons,
          h_step_hyp_48170 matrix_eq_lem_2288 ((idealSchemeIdealDef L).map f), h_step_hyp_48170 matrix_eq_lem_2288 (L.map f), ih]

theorem SchemesCurvesNs256.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : SchemesCurvesNs256 L L') :
    SchemesCurvesNs256 (L.map f) (L'.map f) := by
  have e : idealSchemeIdealDef L = idealSchemeIdealDef L' := h
  show idealSchemeIdealDef (L.map f) = idealSchemeIdealDef (L'.map f)
  rw [← schemes_curves_eq_of_ideal_scheme_lem_972 f hf L, ← schemes_curves_eq_of_ideal_scheme_lem_972 f hf L', e]

def IsIdealEqPred16 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}) (E' : List T.scheme.IdealSheafData), T.CoreArithmeticModelNs →
    SchemesCurvesNs256 T.boundary E' → (T.idealDef_138 E').CoreArithmeticModelNs

def IsSchemesCurvesIffPred20 (T : SchemesCurvesNs932.{u}) : Prop :=
  ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)

theorem schemes_curves_le_lem_36 (T : SchemesCurvesNs932.{u}) :
    T.IsSchemesCurvesIffPred20 ↔ ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def IsSchemesCurvesPropPred64 (T : SchemesCurvesNs932.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hft
  haveI : IsNoetherianRing T.base := inferInstance
  SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult

end SchemesCurvesNs932

namespace SchemesCurvesNs590

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def IsSuppIffPred (s : SchemesCurvesNs590 p I m E) (t : ℕ) : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)))

theorem supp_iff_lem_58 (s : SchemesCurvesNs590 p I m E) (t : ℕ)
    (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) :
    x ∈ s.IsSuppIffPred t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem supp_mem_lem_40 (s : SchemesCurvesNs590 p I m E) (t : ℕ)
    (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) :
    x ∈ s.IsSuppIffPred t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) := by
  rw [supp_iff_lem_58]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def schemesCurvesDef_342 (s : SchemesCurvesNs590 p I m E) (j t : ℕ) :
    Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))

theorem supp_ne_lem (s : SchemesCurvesNs590 p I m E) (j t : ℕ)
    (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) :
    x ∈ s.schemesCurvesDef_342 j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem schemes_curves_subset_lem_2 (s : SchemesCurvesNs590 p I m E) (j t : ℕ) :
    s.schemesCurvesDef_342 j t ⊆ s.IsSuppIffPred t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (supp_ne_lem s j t x).mp hx
  exact (supp_mem_lem_40 s t x).mpr ⟨i, hxi⟩

end SchemesCurvesNs590

structure SchemesCurvesNs734 (P : ℕ → Prop) (A B : SchemesCurvesNs54.{u}) : Prop where
  cert : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ i, i < (A T).toSchemesCurvesNs174.length →
      SchemesCurvesNs542 ((A T).toSchemesCurvesNs174.IsAbsEqPred4 i) ((A T).schemesCurvesDef_454 i) ((A T).ideal i) T.mult
        ((A T).IsSuppIffPred i) ((A T).toSchemesCurvesNs174.center i)
  prop_fld_30 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    T.boundary = [] → T.IsSchemesCurvesIffPred20 →
    (A T).toSchemesCurvesNs174.SchemesCurvesNs26 (B T).toSchemesCurvesNs174
  base_change : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  val_fld_6256 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  center_nonempty : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ i, i < (A T).toSchemesCurvesNs174.length →
      (((A T).toSchemesCurvesNs174.center i).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 i)).Nonempty
  schemes_curves_prop_of_ideal_scheme_lem_80 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → (A T).IsSchemesCurvesIffPred30
  val_fld_6136 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      SchemesCurvesNs566 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_3690 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      SchemesCurvesNs138 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_4784 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (A T).toSchemesCurvesNs174.length = 0

theorem schemes_curves_prop_lem_392 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : SchemesCurvesNs54.{u}) : SchemesCurvesNs734 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem SchemesCurvesNs734.mono {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs734 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    SchemesCurvesNs734 Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.prop_fld_30 T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' h_step_hyp_35208 hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' h_step_hyp_35208 hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' h_step_hyp_35208 hV' hQ'
    exact hs.val_fld_6256 T hV (hQP _ hQ) L f E' h_step_hyp_35208 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.schemes_curves_prop_of_ideal_scheme_lem_80 T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' h_step_hyp_35208 hV' hQ'
    exact hs.val_fld_6136 T hV (hQP _ hQ) Y q h hq E' h_step_hyp_35208 hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' h_step_hyp_35208 hV' hQ'
    exact hs.val_fld_3690 T hV (hQP _ hQ) Y q h hq E' h_step_hyp_35208 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.val_fld_4784 T hV (hQP _ hQ)

theorem SchemesCurvesNs734.schemes_curves_prop_of_scheme_lem_346 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs734 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim) :
    SchemesCurvesNs566 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 :=
  hs.val_fld_6136 T hV hP Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP'

theorem SchemesCurvesNs734.schemes_curves_prop_of_surj_scheme_lem {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs734 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim) :
    SchemesCurvesNs138 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_3690 T hV hP Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP'

theorem SchemesCurvesNs734.schemes_curves_prop_lem_362 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs734 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim) :
    SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.base_change T hV hP L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP'

theorem SchemesCurvesNs734.schemes_curves_prop_lem_828 {P : ℕ → Prop}
    {A B : SchemesCurvesNs54.{u}} (hs : SchemesCurvesNs734 P A B) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim) :
    SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_6256 T hV hP L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP'

structure SchemesCurvesNs716 (P : ℕ → Prop) (A B : SchemesCurvesNs54.{u}) : Prop
    extends SchemesCurvesNs734 P A B where
  prop_fld_2210 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    IsIdealAbsIdealIffPred2 ((A T).ideal (A T).toSchemesCurvesNs174.length) T.mult = ∅
  prop_fld_1996 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
    ∀ t, t < (A T).toSchemesCurvesNs174.length →
      ∃ J : ((A T).toSchemesCurvesNs174.IsAbsEqPred4 t).IdealSheafData,
        SchemesCurvesNs420 J ∧
        (∀ x : ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 t), x ∉ (A T).IsSuppIffPred t →
          ∃ V : ((A T).toSchemesCurvesNs174.IsAbsEqPred4 t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        SchemesCurvesNs542 ((A T).toSchemesCurvesNs174.IsAbsEqPred4 t) ((A T).schemesCurvesDef_454 t) J T.mult
          ((A T).IsSuppIffPred t) ((A T).toSchemesCurvesNs174.center t)

theorem schemes_curves_prop_lem_1210 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : SchemesCurvesNs54.{u}) : SchemesCurvesNs716 P A B :=
  ⟨schemes_curves_prop_lem_392 P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem SchemesCurvesNs716.mono {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs716 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    SchemesCurvesNs716 Q A B :=
  ⟨hs.toSchemesCurvesNs734.mono Q hQP,
    fun T hV hQ => hs.prop_fld_2210 T hV (hQP _ hQ),
    fun T hV hQ => hs.prop_fld_1996 T hV (hQP _ hQ)⟩

structure SchemesCurvesNs436 (P : ℕ → Prop) (A B : SchemesCurvesNs54.{u}) : Prop where
  cert : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ i, i < (A T).toSchemesCurvesNs174.length →
      SchemesCurvesNs130 ((A T).toSchemesCurvesNs174.IsAbsEqPred4 i) ((A T).schemesCurvesDef_454 i) ((A T).ideal i) T.mult
        ((A T).IsSuppIffPred i) ((A T).toSchemesCurvesNs174.center i)
  base_change : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesIffPred20 →
      SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  val_fld_6256 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesIffPred20 →
      SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  pushforward : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.schemesCurvesDef_52 = q →
      IsIdealSchemePropPred2 T.schemesCurvesDef_52 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).CoreArithmeticModelNs →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = idealSchemeIdealDef_14 e J →
      SchemesCurvesNs960 e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  order_le : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ i, i ≤ (A T).toSchemesCurvesNs174.length →
      ∀ x : ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 i), idealIdealDef_62 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ i, i < (A T).toSchemesCurvesNs174.length →
      (((A T).toSchemesCurvesNs174.center i).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 i)).Nonempty
  schemes_curves_prop_of_ideal_scheme_lem_80 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 → (A T).IsSchemesCurvesIffPred30
  val_fld_6136 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20 →
      SchemesCurvesNs566 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_3690 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20 →
      SchemesCurvesNs138 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_4784 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim → T.IsSchemesCurvesIffPred20 →
    IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (A T).toSchemesCurvesNs174.length = 0

theorem schemes_curves_prop_lem_450 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : SchemesCurvesNs54.{u}) : SchemesCurvesNs436 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem SchemesCurvesNs436.mono {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs436 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    SchemesCurvesNs436 Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' h_step_hyp_35208 hV' hQ' h_eq_hyp_4800
    exact hs.base_change T hV (hQP _ hQ) hO L f E' h_step_hyp_35208 hV' (hQP _ hQ') h_eq_hyp_4800
  · intro T hV hQ hO L _ _ f E' h_step_hyp_35208 hV' hQ' h_eq_hyp_4800
    exact hs.val_fld_6256 T hV (hQP _ hQ) hO L f E' h_step_hyp_35208 hV' (hQP _ hQ') h_eq_hyp_4800
  · intro T hV hQ hO hb hm Y q e _ hq artin_galois_eq_lem_3870 J hV' hdim coreArithmeticDef_2274
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq artin_galois_eq_lem_3870 J hV' hdim coreArithmeticDef_2274
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.schemes_curves_prop_of_ideal_scheme_lem_80 T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' h_step_hyp_35208 hV' hQ' h_eq_hyp_4800
    exact hs.val_fld_6136 T hV (hQP _ hQ) hO Y q h hq E' h_step_hyp_35208 hV' (hQP _ hQ') h_eq_hyp_4800
  · intro T hV hQ hO Y q h _ _ hq E' h_step_hyp_35208 hV' hQ' h_eq_hyp_4800
    exact hs.val_fld_3690 T hV (hQP _ hQ) hO Y q h hq E' h_step_hyp_35208 hV' (hQP _ hQ') h_eq_hyp_4800
  · intro T hV hQ hO
    exact hs.val_fld_4784 T hV (hQP _ hQ) hO

theorem SchemesCurvesNs436.schemes_curves_prop_of_scheme_lem_346 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs436 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : T.IsSchemesCurvesIffPred20) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim)
    (h_eq_hyp_4800 : (T.schemeDef_36 Y q h).IsSchemesCurvesIffPred20) :
    SchemesCurvesNs566 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_6136 T hV hP hO Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP' h_eq_hyp_4800

theorem SchemesCurvesNs436.schemes_curves_prop_of_surj_scheme_lem {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs436 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : T.IsSchemesCurvesIffPred20) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim)
    (h_eq_hyp_4800 : (T.schemeDef_36 Y q h).IsSchemesCurvesIffPred20) :
    SchemesCurvesNs138 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_3690 T hV hP hO Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP' h_eq_hyp_4800

theorem SchemesCurvesNs436.schemes_curves_prop_lem_362 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs436 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : T.IsSchemesCurvesIffPred20) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim)
    (h_eq_hyp_4800 : (T.injDef L f).IsSchemesCurvesIffPred20) :
    SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.base_change T hV hP hO L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP' h_eq_hyp_4800

theorem SchemesCurvesNs436.schemes_curves_prop_lem_828 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs436 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : T.IsSchemesCurvesIffPred20) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim)
    (h_eq_hyp_4800 : (T.injDef L f).IsSchemesCurvesIffPred20) :
    SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_6256 T hV hP hO L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) hV' hP' h_eq_hyp_4800

structure SchemesCurvesNs880 (P : ℕ → Prop) (j : ℕ) (A B : SchemesCurvesNs54.{u}) : Prop where
  base_change : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      E'.take (j + 1) = (T.injDef L f).boundary.take (j + 1) →
    ∀ hV' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs,
      P ((T.injDef L f).idealDef_138 E').dim →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesIffPred20 →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262 →
      j < ((T.injDef L f).idealDef_138 E').boundary.length →
      SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  val_fld_6256 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      E'.take (j + 1) = (T.injDef L f).boundary.take (j + 1) →
    ∀ hV' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs,
      P ((T.injDef L f).idealDef_138 E').dim →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesIffPred20 →
      ((T.injDef L f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262 →
      j < ((T.injDef L f).idealDef_138 E').boundary.length →
      SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174
  order_le : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ i, i ≤ (A T).toSchemesCurvesNs174.length →
      ∀ x : ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 i), idealIdealDef_62 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ i, i < (A T).toSchemesCurvesNs174.length →
      (((A T).toSchemesCurvesNs174.center i).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 i)).Nonempty
  pushforward : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).CoreArithmeticModelNs →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      SchemesCurvesNs960 (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  shape : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toSchemesCurvesNs174.IsAbsEqPred4 t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toSchemesCurvesNs174.length, IsIdealSchemePropPred2 ((A T).schemesCurvesDef_454 t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toSchemesCurvesNs174.isoZero.hom ∧
      (∀ t < (A T).toSchemesCurvesNs174.length,
        (((A T).toSchemesCurvesNs174.center t).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 t)) ⊆
          (((D t).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 t)))) ∧
      (b = true →
        0 < (A T).toSchemesCurvesNs174.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toSchemesCurvesNs174.center 0).support : Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 0)))) ∧
        D 1 = (D 0).comap ((A T).toSchemesCurvesNs174.schemesCurvesDef_78 0)) ∧
      (∀ t < (A T).toSchemesCurvesNs174.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = idealIdealSchemeDef_4 ((A T).toSchemesCurvesNs174.schemesCurvesDef_78 t)
          ((A T).toSchemesCurvesNs174.center t) (D t)) ∧
      (IsIdealAbsIdealIffPred2 (A T).idealDef_48 T.mult ∩
        (((D (A T).toSchemesCurvesNs174.length).support :
          Set ↥((A T).toSchemesCurvesNs174.IsAbsEqPred4 (A T).toSchemesCurvesNs174.length)))) = ∅ ∧
      (∀ t < (A T).toSchemesCurvesNs174.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          SchemesCurvesNs420 J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).schemesCurvesDef_342 j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          SchemesCurvesNs542 (D t).subscheme ((D t).subschemeι ≫ (A T).schemesCurvesDef_454 t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).schemesCurvesDef_342 j t)
            (((A T).toSchemesCurvesNs174.center t).comap (D t).subschemeι))
  val_fld_6136 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      E'.take (j + 1) = (T.schemeDef_36 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs,
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20 →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262 →
      j < ((T.schemeDef_36 Y q h).idealDef_138 E').boundary.length →
      SchemesCurvesNs566 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_3690 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim → T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
      E'.take (j + 1) = (T.schemeDef_36 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs,
      P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20 →
      ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262 →
      j < ((T.schemeDef_36 Y q h).idealDef_138 E').boundary.length →
      SchemesCurvesNs138 h (A ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
        (A T).toSchemesCurvesNs174
  val_fld_4784 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), P T.dim →
    T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
    IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (A T).toSchemesCurvesNs174.length = 0

theorem schemes_curves_prop_lem_520 (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : SchemesCurvesNs54.{u}) : SchemesCurvesNs880 P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem SchemesCurvesNs880.mono {P : ℕ → Prop} {j : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs880 P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    SchemesCurvesNs880 Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' h_step_hyp_35208 h_step_hyp_6998 hV' hQ' h_eq_hyp_4800 hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' h_step_hyp_35208 h_step_hyp_6998 hV' (hQP _ hQ') h_eq_hyp_4800 hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' h_step_hyp_35208 h_step_hyp_6998 hV' hQ' h_eq_hyp_4800 hD' hj'
    exact hs.val_fld_6256 T hV (hQP _ hQ) hO hD hj L f E' h_step_hyp_35208 h_step_hyp_6998 hV' (hQP _ hQ') h_eq_hyp_4800
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim coreArithmeticDef_2274
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim coreArithmeticDef_2274
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' h_step_hyp_35208 h_step_hyp_6998 hV' hQ' h_eq_hyp_4800 hD' hj'
    exact hs.val_fld_6136 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_step_hyp_35208 h_step_hyp_6998 hV' (hQP _ hQ')
      h_eq_hyp_4800 hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' h_step_hyp_35208 h_step_hyp_6998 hV' hQ' h_eq_hyp_4800 hD' hj'
    exact hs.val_fld_3690 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_step_hyp_35208 h_step_hyp_6998 hV'
      (hQP _ hQ') h_eq_hyp_4800 hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.val_fld_4784 T hV (hQP _ hQ) hO hD hj hcs

theorem SchemesCurvesNs880.schemes_curves_prop_of_scheme_lem_346 {P : ℕ → Prop} {j : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hs : SchemesCurvesNs880 P j A B) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hP : P T.dim) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim)
    (h_eq_hyp_4800 : (T.schemeDef_36 Y q h).IsSchemesCurvesIffPred20)
    (hD' : (T.schemeDef_36 Y q h).IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (hj' : j < (T.schemeDef_36 Y q h).boundary.length) :
    SchemesCurvesNs566 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_6136 T hV hP hO hD hj Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) rfl hV' hP' h_eq_hyp_4800 hD' hj'

theorem SchemesCurvesNs880.schemes_curves_prop_of_surj_scheme_lem {P : ℕ → Prop} {j : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hs : SchemesCurvesNs880 P j A B) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hP : P T.dim) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hP' : P (T.schemeDef_36 Y q h).dim)
    (h_eq_hyp_4800 : (T.schemeDef_36 Y q h).IsSchemesCurvesIffPred20)
    (hD' : (T.schemeDef_36 Y q h).IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (hj' : j < (T.schemeDef_36 Y q h).boundary.length) :
    SchemesCurvesNs138 h (A (T.schemeDef_36 Y q h)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_3690 T hV hP hO hD hj Y q h hq (T.schemeDef_36 Y q h).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) rfl hV' hP' h_eq_hyp_4800 hD' hj'

theorem SchemesCurvesNs880.schemes_curves_prop_lem_362 {P : ℕ → Prop} {j : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hs : SchemesCurvesNs880 P j A B) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hP : P T.dim) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim)
    (h_eq_hyp_4800 : (T.injDef L f).IsSchemesCurvesIffPred20)
    (hD' : (T.injDef L f).IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (hj' : j < (T.injDef L f).boundary.length) :
    SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.base_change T hV hP hO hD hj L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) rfl hV' hP' h_eq_hyp_4800 hD' hj'

theorem SchemesCurvesNs880.schemes_curves_prop_lem_828 {P : ℕ → Prop} {j : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hs : SchemesCurvesNs880 P j A B) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hP : P T.dim) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.injDef L f).CoreArithmeticModelNs) (hP' : P (T.injDef L f).dim)
    (h_eq_hyp_4800 : (T.injDef L f).IsSchemesCurvesIffPred20)
    (hD' : (T.injDef L f).IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (hj' : j < (T.injDef L f).boundary.length) :
    SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (A (T.injDef L f)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  exact hs.val_fld_6256 T hV hP hO hD hj L f (T.injDef L f).boundary
    (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _) rfl hV' hP' h_eq_hyp_4800 hD' hj'

structure SchemesCurvesNs544 (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) : Prop where
  shift : ∀ (T : SchemesCurvesNs932.{u}), P T.dim → T.IsSchemesCurvesIffPred20 →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52, T.IsSchemesCurvesPropPred64 hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 E₁ E₁' → SchemesCurvesNs932.SchemesCurvesNs256 E₂ E₂' →
      (T.idealDef_138 (E₁ ++ D :: E₂)).CoreArithmeticModelNs →
      (T.idealDef_138 (E₁' ++ D :: E₂')).CoreArithmeticModelNs →
      ((A E₁.length) (T.idealDef_138 (E₁ ++ D :: E₂))).toSchemesCurvesNs174.SchemesCurvesNs26
        ((A E₁'.length) (T.idealDef_138 (E₁' ++ D :: E₂'))).toSchemesCurvesNs174

theorem schemes_curves_prop_lem_1508 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → SchemesCurvesNs54.{u}) : SchemesCurvesNs544 P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem SchemesCurvesNs544.mono {P : ℕ → Prop} {A : ℕ → SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs544 P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    SchemesCurvesNs544 Q A := by
  refine ⟨?_⟩
  intro T h_step_hyp_19510 hO hft hD E₁ E₂ E₁' E₂' D h_step_hyp_15056 h_step_hyp_46500 hV hV'
  exact hs.shift T (hQP _ h_step_hyp_19510) hO hft hD E₁ E₂ E₁' E₂' D h_step_hyp_15056 h_step_hyp_46500 hV hV'

def IsIdealSchemePropPred12 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), SchemesCurvesNs542 W q I m Mem Z

theorem schemes_curves_prop_of_ideal_scheme_lem_264 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    IsIdealSchemePropPred12 k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), SchemesCurvesNs542 W q I m Mem Z := Iff.rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_490 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W q I m Mem Z) : IsIdealSchemePropPred12 k W I m Mem Z :=
  ⟨q, h⟩

theorem schemes_curves_prop_of_ideal_supp_lem_92 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    IsIdealSchemePropPred12 k W I m Mem Z :=
  ⟨q, SchemesCurvesNs542.val_fld_2724 h⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_150 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : IsIdealSchemePropPred12 k W I m Mem Z :=
  ⟨q, SchemesCurvesNs542.abs_le_lem_2164 hm⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_362 {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem h_subset_hyp_44 : Set ↥W} {Z : W.IdealSheafData}
    (h : IsIdealSchemePropPred12 k W I m Mem Z) (hsub : Mem ⊆ h_subset_hyp_44) : IsIdealSchemePropPred12 k W I m h_subset_hyp_44 Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, schemes_curves_prop_of_ideal_scheme_lem_288 hsub hq⟩

theorem SchemesCurvesNs734.schemes_curves_prop_lem_1296 {P : ℕ → Prop} {A B : SchemesCurvesNs54.{u}}
    (hs : SchemesCurvesNs734 P A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toSchemesCurvesNs174.length) :
    IsIdealSchemePropPred12 T.base ((A T).toSchemesCurvesNs174.IsAbsEqPred4 t) ((A T).ideal t) T.mult
      ((A T).IsSuppIffPred t) ((A T).toSchemesCurvesNs174.center t) :=
  ⟨(A T).schemesCurvesDef_454 t, hs.cert T hV hP t ht⟩

end SchemesCurvesNs936
