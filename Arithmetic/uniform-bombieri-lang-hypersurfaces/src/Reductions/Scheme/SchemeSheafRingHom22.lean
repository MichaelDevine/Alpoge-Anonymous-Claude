import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafComapLe
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_78 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem scheme_eq_lem_87 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (schemeDef_78 f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem scheme_eq_lem_51 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (schemeDef_78 f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← scheme_eq_lem_87 f, Iso.inv_hom_id_assoc]

namespace AuxNs6492

def aux_sym_1880 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  aux_sym_535 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem eq_of_scheme_lem_129 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).base = T.base := rfl

@[simp] theorem eq_of_scheme_lem_192 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).scheme = Y := rfl

@[simp] theorem eq_of_scheme_lem_432 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).mult = T.mult := rfl

theorem eq_of_scheme_lem_410 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).aux_sym_535 = q := rfl

theorem comap_eq_of_scheme_lem_35 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).ideal = T.ideal.comap h := rfl

theorem comap_eq_of_scheme_lem_41 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def aux_sym_125 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    AuxNs6492.{u} where
  base := L
  scheme := pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)
  aux_sym_535 := pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f)
  ideal := T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))

@[simp] theorem eq_of_ring_hom_lem_355 (T : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.aux_sym_125 L f).base = L := rfl

@[simp] theorem eq_of_ring_hom_lem_217 (T : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.aux_sym_125 L f).mult = T.mult := rfl

theorem eq_of_ring_hom_lem_201 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).scheme = pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f) := rfl

theorem eq_of_ring_hom_lem_313 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).aux_sym_535 = pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f) := rfl

theorem comap_of_ring_hom_lem (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).ideal =
      T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := rfl

theorem comap_of_ring_hom_lem_6 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) := rfl

def subst (T : AuxNs6492.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  aux_sym_535 := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem eq_of_scheme_sheaf_lem_128 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_334 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_301 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem eq_of_scheme_sheaf_lem_262 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).aux_sym_535 = q := rfl

theorem eq_of_scheme_sheaf_lem_15 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem eq_of_scheme_sheaf_lem_191 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def aux_sym_5079 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  aux_sym_535 := T.aux_sym_535
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem eq_of_sheaf_list_lem_28 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).base = T.base := rfl

@[simp] theorem eq_of_sheaf_list_lem_37 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).scheme = T.scheme := rfl

@[simp] theorem eq_of_sheaf_list_lem_30 (T : AuxNs6492.{u})
    (E : List T.scheme.IdealSheafData) : (T.aux_sym_5079 E).aux_sym_535 = T.aux_sym_535 := rfl

@[simp] theorem eq_of_sheaf_list_lem_14 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).ideal = T.ideal := rfl

@[simp] theorem eq_of_sheaf_list_lem_26 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).mult = T.mult := rfl

@[simp] theorem eq_of_sheaf_list_lem_34 (T : AuxNs6492.{u})
    (E : List T.scheme.IdealSheafData) : (T.aux_sym_5079 E).boundary = E := rfl

@[simp] theorem eq_of_sheaf_list_lem_6 (T : AuxNs6492.{u}) (E : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).dim = T.dim := rfl

@[simp] theorem aux_eq_lem_16099 (T : AuxNs6492.{u}) :
    T.aux_sym_5079 T.boundary = T := rfl

def schemeSheafListDef_7 {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def AuxNs1775 {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  schemeSheafListDef_7 E = schemeSheafListDef_7 E'

theorem iff_of_scheme_sheaf_lem_17 {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    AuxNs1775 E E' ↔ schemeSheafListDef_7 E = schemeSheafListDef_7 E' := Iff.rfl

theorem AuxNs1775.aux_sym_169 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    AuxNs1775 E E := rfl

theorem AuxNs1775.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : AuxNs1775 E E') : AuxNs1775 E' E := Eq.symm h

theorem AuxNs1775.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : AuxNs1775 E E') (h' : AuxNs1775 E' E'') : AuxNs1775 E E'' := Eq.trans h h'

theorem eq_of_scheme_sheaf_lem_313 {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    schemeSheafListDef_7 (A ++ B) = schemeSheafListDef_7 A ++ schemeSheafListDef_7 B := by
  simp [schemeSheafListDef_7, List.filter_append]

theorem AuxNs1775.aux_lem_317 {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : AuxNs1775 L₁ L₁') (h₂ : AuxNs1775 L₂ L₂') :
    AuxNs1775 (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : schemeSheafListDef_7 L₁ = schemeSheafListDef_7 L₁' := h₁
  have e₂ : schemeSheafListDef_7 L₂ = schemeSheafListDef_7 L₂' := h₂
  show schemeSheafListDef_7 (L₁ ++ L₂) = schemeSheafListDef_7 (L₁' ++ L₂')
  rw [eq_of_scheme_sheaf_lem_313, eq_of_scheme_sheaf_lem_313, e₁, e₂]

private theorem eq_of_scheme_sheaf_lem_333 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    schemeSheafListDef_7 ((schemeSheafListDef_7 L).map f) = schemeSheafListDef_7 (L.map f) := by
  have h_step_52338 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, schemeSheafListDef_7 (a :: M) = schemeSheafListDef_7 M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [schemeSheafListDef_7, hb]
  have h_step_42622 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, schemeSheafListDef_7 (a :: M) = a :: schemeSheafListDef_7 M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [schemeSheafListDef_7, hb]
  induction L with
  | nil => simp [schemeSheafListDef_7]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have aux_sym_8343 : f a = ⊤ := by rw [ha]; exact hf
      rw [h_step_52338 ha L, List.map_cons, h_step_52338 aux_sym_8343 (L.map f), ih]
    · by_cases aux_sym_8343 : f a = ⊤
      · rw [h_step_42622 ha L, List.map_cons, List.map_cons,
          h_step_52338 aux_sym_8343 ((schemeSheafListDef_7 L).map f), h_step_52338 aux_sym_8343 (L.map f), ih]
      · rw [h_step_42622 ha L, List.map_cons, List.map_cons,
          h_step_42622 aux_sym_8343 ((schemeSheafListDef_7 L).map f), h_step_42622 aux_sym_8343 (L.map f), ih]

theorem AuxNs1775.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : AuxNs1775 L L') :
    AuxNs1775 (L.map f) (L'.map f) := by
  have e : schemeSheafListDef_7 L = schemeSheafListDef_7 L' := h
  show schemeSheafListDef_7 (L.map f) = schemeSheafListDef_7 (L'.map f)
  rw [← eq_of_scheme_sheaf_lem_333 f hf L, ← eq_of_scheme_sheaf_lem_333 f hf L', e]

def sheafListDef_7 : Prop :=
  ∀ (T : AuxNs6492.{u}) (E' : List T.scheme.IdealSheafData), T.AuxNs91 →
    AuxNs1775 T.boundary E' → (T.aux_sym_5079 E').AuxNs91

def auxDef_7325 (T : AuxNs6492.{u}) : Prop :=
  ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)

theorem aux_iff_lem_225 (T : AuxNs6492.{u}) :
    T.auxDef_7325 ↔ ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def auxDef_9185 (T : AuxNs6492.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hft
  haveI : IsNoetherianRing T.base := inferInstance
  AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult

end AuxNs6492

namespace AuxNs4161

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def iUnionDef_4 (s : AuxNs4161 p I m E) (t : ℕ) : Set ↥(s.toAuxStruct71.auxDef_136 t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toAuxStruct71.auxDef_136 t)))

theorem aux_iff_lem_1651 (s : AuxNs4161 p I m E) (t : ℕ)
    (x : ↥(s.toAuxStruct71.auxDef_136 t)) :
    x ∈ s.iUnionDef_4 t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toAuxStruct71.auxDef_136 t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toAuxStruct71.auxDef_136 t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toAuxStruct71.auxDef_136 t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem aux_iff_lem_899 (s : AuxNs4161 p I m E) (t : ℕ)
    (x : ↥(s.toAuxStruct71.auxDef_136 t)) :
    x ∈ s.iUnionDef_4 t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toAuxStruct71.auxDef_136 t)) := by
  rw [aux_iff_lem_1651]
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

def iUnionDef_6 (s : AuxNs4161 p I m E) (j t : ℕ) :
    Set ↥(s.toAuxStruct71.auxDef_136 t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toAuxStruct71.auxDef_136 t))

theorem aux_iff_lem_1711 (s : AuxNs4161 p I m E) (j t : ℕ)
    (x : ↥(s.toAuxStruct71.auxDef_136 t)) :
    x ∈ s.iUnionDef_6 j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toAuxStruct71.auxDef_136 t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toAuxStruct71.auxDef_136 t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toAuxStruct71.auxDef_136 t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem aux_subset_lem_48 (s : AuxNs4161 p I m E) (j t : ℕ) :
    s.iUnionDef_6 j t ⊆ s.iUnionDef_4 t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (aux_iff_lem_1711 s j t x).mp hx
  exact (aux_iff_lem_899 s t x).mpr ⟨i, hxi⟩

end AuxNs4161

structure AuxStruct255 (P : ℕ → Prop) (A B : AuxNs588.{u}) : Prop where
  cert : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ i, i < (A T).toAuxStruct71.length →
      AuxNs3813 ((A T).toAuxStruct71.auxDef_136 i) ((A T).schemeDef_142 i) ((A T).ideal i) T.mult
        ((A T).iUnionDef_4 i) ((A T).toAuxStruct71.center i)
  fld_40 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    T.boundary = [] → T.auxDef_7325 →
    (A T).toAuxStruct71.AuxNs202 (B T).toAuxStruct71
  base_change : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  fld_2766 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  center_nonempty : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ i, i < (A T).toAuxStruct71.length →
      (((A T).toAuxStruct71.center i).support : Set ↥((A T).toAuxStruct71.auxDef_136 i)).Nonempty
  aux_sym_1737 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → (A T).auxDef_11702
  fld_2714 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      AuxNs3978 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_1639 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      AuxNs1146 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_2097 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    aux_sym_2398 T.ideal T.mult = ∅ → (A T).toAuxStruct71.length = 0

theorem aux_lem_8392 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : AuxNs588.{u}) : AuxStruct255 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem AuxStruct255.mono {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxStruct255 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    AuxStruct255 Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.fld_40 T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' h_step_31046 hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' h_step_31046 hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' h_step_31046 hV' hQ'
    exact hs.fld_2766 T hV (hQP _ hQ) L f E' h_step_31046 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.aux_sym_1737 T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' h_step_31046 hV' hQ'
    exact hs.fld_2714 T hV (hQP _ hQ) Y q h hq E' h_step_31046 hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' h_step_31046 hV' hQ'
    exact hs.fld_1639 T hV (hQP _ hQ) Y q h hq E' h_step_31046 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.fld_2097 T hV (hQP _ hQ)

theorem AuxStruct255.of_scheme_lem_199 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxStruct255 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim) :
    AuxNs3978 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 :=
  hs.fld_2714 T hV hP Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP'

theorem AuxStruct255.of_scheme_lem_18 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxStruct255 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim) :
    AuxNs1146 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_1639 T hV hP Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP'

theorem AuxStruct255.of_ring_hom_lem_54 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxStruct255 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim) :
    AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.base_change T hV hP L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP'

theorem AuxStruct255.of_ring_hom_lem_120 {P : ℕ → Prop}
    {A B : AuxNs588.{u}} (hs : AuxStruct255 P A B) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_2766 T hV hP L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP'

structure AuxNs5015 (P : ℕ → Prop) (A B : AuxNs588.{u}) : Prop
    extends AuxStruct255 P A B where
  fld_2761 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    aux_sym_2398 ((A T).ideal (A T).toAuxStruct71.length) T.mult = ∅
  fld_2499 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
    ∀ t, t < (A T).toAuxStruct71.length →
      ∃ J : ((A T).toAuxStruct71.auxDef_136 t).IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥((A T).toAuxStruct71.auxDef_136 t), x ∉ (A T).iUnionDef_4 t →
          ∃ V : ((A T).toAuxStruct71.auxDef_136 t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        AuxNs3813 ((A T).toAuxStruct71.auxDef_136 t) ((A T).schemeDef_142 t) J T.mult
          ((A T).iUnionDef_4 t) ((A T).toAuxStruct71.center t)

theorem aux_lem_24182 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : AuxNs588.{u}) : AuxNs5015 P A B :=
  ⟨aux_lem_8392 P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem AuxNs5015.mono {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs5015 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    AuxNs5015 Q A B :=
  ⟨hs.toAuxStruct255.mono Q hQP,
    fun T hV hQ => hs.fld_2761 T hV (hQP _ hQ),
    fun T hV hQ => hs.fld_2499 T hV (hQP _ hQ)⟩

structure AuxNs3079 (P : ℕ → Prop) (A B : AuxNs588.{u}) : Prop where
  cert : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ i, i < (A T).toAuxStruct71.length →
      AuxNs1066 ((A T).toAuxStruct71.auxDef_136 i) ((A T).schemeDef_142 i) ((A T).ideal i) T.mult
        ((A T).iUnionDef_4 i) ((A T).toAuxStruct71.center i)
  base_change : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_7325 →
      AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  fld_2766 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_7325 →
      AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  pushforward : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.aux_sym_535 = q →
      schemeSheafDef_14 T.aux_sym_535 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).AuxNs91 →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = schemeSheafDef_75 e J →
      AuxNs6746 e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toAuxStruct71
        (A T).toAuxStruct71
  order_le : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ i, i ≤ (A T).toAuxStruct71.length →
      ∀ x : ↥((A T).toAuxStruct71.auxDef_136 i), aux_sym_9990 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ i, i < (A T).toAuxStruct71.length →
      (((A T).toAuxStruct71.center i).support : Set ↥((A T).toAuxStruct71.auxDef_136 i)).Nonempty
  aux_sym_1737 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 → (A T).auxDef_11702
  fld_2714 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325 →
      AuxNs3978 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_1639 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325 →
      AuxNs1146 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_2097 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim → T.auxDef_7325 →
    aux_sym_2398 T.ideal T.mult = ∅ → (A T).toAuxStruct71.length = 0

theorem aux_lem_9544 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : AuxNs588.{u}) : AuxNs3079 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem AuxNs3079.mono {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs3079 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    AuxNs3079 Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' h_step_31046 hV' hQ' h_step_27837
    exact hs.base_change T hV (hQP _ hQ) hO L f E' h_step_31046 hV' (hQP _ hQ') h_step_27837
  · intro T hV hQ hO L _ _ f E' h_step_31046 hV' hQ' h_step_27837
    exact hs.fld_2766 T hV (hQP _ hQ) hO L f E' h_step_31046 hV' (hQP _ hQ') h_step_27837
  · intro T hV hQ hO hb hm Y q e _ hq aux_sym_4289 J hV' hdim aux_sym_8526
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq aux_sym_4289 J hV' hdim aux_sym_8526
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.aux_sym_1737 T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' h_step_31046 hV' hQ' h_step_27837
    exact hs.fld_2714 T hV (hQP _ hQ) hO Y q h hq E' h_step_31046 hV' (hQP _ hQ') h_step_27837
  · intro T hV hQ hO Y q h _ _ hq E' h_step_31046 hV' hQ' h_step_27837
    exact hs.fld_1639 T hV (hQP _ hQ) hO Y q h hq E' h_step_31046 hV' (hQP _ hQ') h_step_27837
  · intro T hV hQ hO
    exact hs.fld_2097 T hV (hQP _ hQ) hO

theorem AuxNs3079.of_scheme_lem_199 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs3079 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : T.auxDef_7325) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim)
    (h_step_27837 : (T.aux_sym_1880 Y q h).auxDef_7325) :
    AuxNs3978 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_2714 T hV hP hO Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP' h_step_27837

theorem AuxNs3079.of_scheme_lem_18 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs3079 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : T.auxDef_7325) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim)
    (h_step_27837 : (T.aux_sym_1880 Y q h).auxDef_7325) :
    AuxNs1146 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_1639 T hV hP hO Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP' h_step_27837

theorem AuxNs3079.of_ring_hom_lem_54 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs3079 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : T.auxDef_7325) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim)
    (h_step_27837 : (T.aux_sym_125 L f).auxDef_7325) :
    AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.base_change T hV hP hO L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP' h_step_27837

theorem AuxNs3079.of_ring_hom_lem_120 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxNs3079 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : T.auxDef_7325) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim)
    (h_step_27837 : (T.aux_sym_125 L f).auxDef_7325) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_2766 T hV hP hO L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) hV' hP' h_step_27837

structure AuxNs6162 (P : ℕ → Prop) (j : ℕ) (A B : AuxNs588.{u}) : Prop where
  base_change : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      E'.take (j + 1) = (T.aux_sym_125 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91,
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_7325 →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769 →
      j < ((T.aux_sym_125 L f).aux_sym_5079 E').boundary.length →
      AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  fld_2766 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      E'.take (j + 1) = (T.aux_sym_125 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91,
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_7325 →
      ((T.aux_sym_125 L f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769 →
      j < ((T.aux_sym_125 L f).aux_sym_5079 E').boundary.length →
      AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (A T).toAuxStruct71
  order_le : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ i, i ≤ (A T).toAuxStruct71.length →
      ∀ x : ↥((A T).toAuxStruct71.auxDef_136 i), aux_sym_9990 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ i, i < (A T).toAuxStruct71.length →
      (((A T).toAuxStruct71.center i).support : Set ↥((A T).toAuxStruct71.auxDef_136 i)).Nonempty
  pushforward : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).AuxNs91 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      AuxNs6746 (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toAuxStruct71
        (A T).toAuxStruct71
  shape : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toAuxStruct71.auxDef_136 t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toAuxStruct71.length, schemeSheafDef_14 ((A T).schemeDef_142 t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toAuxStruct71.isoZero.hom ∧
      (∀ t < (A T).toAuxStruct71.length,
        (((A T).toAuxStruct71.center t).support : Set ↥((A T).toAuxStruct71.auxDef_136 t)) ⊆
          (((D t).support : Set ↥((A T).toAuxStruct71.auxDef_136 t)))) ∧
      (b = true →
        0 < (A T).toAuxStruct71.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toAuxStruct71.center 0).support : Set ↥((A T).toAuxStruct71.auxDef_136 0)))) ∧
        D 1 = (D 0).comap ((A T).toAuxStruct71.aux_sym_1013 0)) ∧
      (∀ t < (A T).toAuxStruct71.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = schemeSheafDef_9 ((A T).toAuxStruct71.aux_sym_1013 t)
          ((A T).toAuxStruct71.center t) (D t)) ∧
      (aux_sym_2398 (A T).sheafDef_6 T.mult ∩
        (((D (A T).toAuxStruct71.length).support :
          Set ↥((A T).toAuxStruct71.auxDef_136 (A T).toAuxStruct71.length)))) = ∅ ∧
      (∀ t < (A T).toAuxStruct71.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          AuxNs2963 J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).iUnionDef_6 j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          AuxNs3813 (D t).subscheme ((D t).subschemeι ≫ (A T).schemeDef_142 t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).iUnionDef_6 j t)
            (((A T).toAuxStruct71.center t).comap (D t).subschemeι))
  fld_2714 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      E'.take (j + 1) = (T.aux_sym_1880 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91,
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325 →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769 →
      j < ((T.aux_sym_1880 Y q h).aux_sym_5079 E').boundary.length →
      AuxNs3978 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_1639 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim → T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
      E'.take (j + 1) = (T.aux_sym_1880 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91,
      P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325 →
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769 →
      j < ((T.aux_sym_1880 Y q h).aux_sym_5079 E').boundary.length →
      AuxNs1146 h (A ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
        (A T).toAuxStruct71
  fld_2097 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), P T.dim →
    T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
    aux_sym_2398 T.ideal T.mult = ∅ → (A T).toAuxStruct71.length = 0

theorem aux_lem_10705 (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : AuxNs588.{u}) : AuxNs6162 P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem AuxNs6162.mono {P : ℕ → Prop} {j : ℕ} {A B : AuxNs588.{u}}
    (hs : AuxNs6162 P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    AuxNs6162 Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' h_step_31046 h_step_6131 hV' hQ' h_step_27837 hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' h_step_31046 h_step_6131 hV' (hQP _ hQ') h_step_27837 hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' h_step_31046 h_step_6131 hV' hQ' h_step_27837 hD' hj'
    exact hs.fld_2766 T hV (hQP _ hQ) hO hD hj L f E' h_step_31046 h_step_6131 hV' (hQP _ hQ') h_step_27837
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim aux_sym_8526
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim aux_sym_8526
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' h_step_31046 h_step_6131 hV' hQ' h_step_27837 hD' hj'
    exact hs.fld_2714 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_step_31046 h_step_6131 hV' (hQP _ hQ')
      h_step_27837 hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' h_step_31046 h_step_6131 hV' hQ' h_step_27837 hD' hj'
    exact hs.fld_1639 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_step_31046 h_step_6131 hV'
      (hQP _ hQ') h_step_27837 hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.fld_2097 T hV (hQP _ hQ) hO hD hj hcs

theorem AuxNs6162.of_scheme_lem_199 {P : ℕ → Prop} {j : ℕ}
    {A B : AuxNs588.{u}} (hs : AuxNs6162 P j A B) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hP : P T.dim) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim)
    (h_step_27837 : (T.aux_sym_1880 Y q h).auxDef_7325)
    (hD' : (T.aux_sym_1880 Y q h).auxDef_9185 hV'.fld_2769)
    (hj' : j < (T.aux_sym_1880 Y q h).boundary.length) :
    AuxNs3978 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_2714 T hV hP hO hD hj Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) rfl hV' hP' h_step_27837 hD' hj'

theorem AuxNs6162.of_scheme_lem_18 {P : ℕ → Prop} {j : ℕ}
    {A B : AuxNs588.{u}} (hs : AuxNs6162 P j A B) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hP : P T.dim) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.aux_sym_535 = q)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hP' : P (T.aux_sym_1880 Y q h).dim)
    (h_step_27837 : (T.aux_sym_1880 Y q h).auxDef_7325)
    (hD' : (T.aux_sym_1880 Y q h).auxDef_9185 hV'.fld_2769)
    (hj' : j < (T.aux_sym_1880 Y q h).boundary.length) :
    AuxNs1146 h (A (T.aux_sym_1880 Y q h)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_1639 T hV hP hO hD hj Y q h hq (T.aux_sym_1880 Y q h).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) rfl hV' hP' h_step_27837 hD' hj'

theorem AuxNs6162.of_ring_hom_lem_54 {P : ℕ → Prop} {j : ℕ}
    {A B : AuxNs588.{u}} (hs : AuxNs6162 P j A B) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hP : P T.dim) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim)
    (h_step_27837 : (T.aux_sym_125 L f).auxDef_7325)
    (hD' : (T.aux_sym_125 L f).auxDef_9185 hV'.fld_2769)
    (hj' : j < (T.aux_sym_125 L f).boundary.length) :
    AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.base_change T hV hP hO hD hj L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) rfl hV' hP' h_step_27837 hD' hj'

theorem AuxNs6162.of_ring_hom_lem_120 {P : ℕ → Prop} {j : ℕ}
    {A B : AuxNs588.{u}} (hs : AuxNs6162 P j A B) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hP : P T.dim) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.aux_sym_125 L f).AuxNs91) (hP' : P (T.aux_sym_125 L f).dim)
    (h_step_27837 : (T.aux_sym_125 L f).auxDef_7325)
    (hD' : (T.aux_sym_125 L f).auxDef_9185 hV'.fld_2769)
    (hj' : j < (T.aux_sym_125 L f).boundary.length) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (A (T.aux_sym_125 L f)).toAuxStruct71 (A T).toAuxStruct71 := by
  exact hs.fld_2766 T hV hP hO hD hj L f (T.aux_sym_125 L f).boundary
    (AuxNs6492.AuxNs1775.aux_sym_169 _) rfl hV' hP' h_step_27837 hD' hj'

structure AuxNs3821 (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) : Prop where
  shift : ∀ (T : AuxNs6492.{u}), P T.dim → T.auxDef_7325 →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535, T.auxDef_9185 hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 E₁ E₁' → AuxNs6492.AuxNs1775 E₂ E₂' →
      (T.aux_sym_5079 (E₁ ++ D :: E₂)).AuxNs91 →
      (T.aux_sym_5079 (E₁' ++ D :: E₂')).AuxNs91 →
      ((A E₁.length) (T.aux_sym_5079 (E₁ ++ D :: E₂))).toAuxStruct71.AuxNs202
        ((A E₁'.length) (T.aux_sym_5079 (E₁' ++ D :: E₂'))).toAuxStruct71

theorem aux_lem_30108 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → AuxNs588.{u}) : AuxNs3821 P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem AuxNs3821.mono {P : ℕ → Prop} {A : ℕ → AuxNs588.{u}}
    (hs : AuxNs3821 P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    AuxNs3821 Q A := by
  refine ⟨?_⟩
  intro T h_step_17269 hO hft hD E₁ E₂ E₁' E₂' D h_step_13291 h_step_41067 hV hV'
  exact hs.shift T (hQP _ h_step_17269) hO hft hD E₁ E₂ E₁' E₂' D h_step_13291 h_step_41067 hV hV'

def schemeSheafDef_59 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), AuxNs3813 W q I m Mem Z

theorem scheme_iff_of_sheaf_lem (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    schemeSheafDef_59 k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), AuxNs3813 W q I m Mem Z := Iff.rfl

theorem of_scheme_sheaf_lem_243 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : AuxNs3813 W q I m Mem Z) : schemeSheafDef_59 k W I m Mem Z :=
  ⟨q, h⟩

theorem of_scheme_sheaf_lem_273 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    schemeSheafDef_59 k W I m Mem Z :=
  ⟨q, AuxNs3813.ctorSchemeSheaf_3 h⟩

theorem of_scheme_sheaf_lem_73 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : schemeSheafDef_59 k W I m Mem Z :=
  ⟨q, AuxNs3813.aux_sym_9646 hm⟩

theorem of_scheme_sheaf_lem_180 {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem h_step_8331 : Set ↥W} {Z : W.IdealSheafData}
    (h : schemeSheafDef_59 k W I m Mem Z) (hsub : Mem ⊆ h_step_8331) : schemeSheafDef_59 k W I m h_step_8331 Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, of_scheme_sheaf_lem_148 hsub hq⟩

theorem AuxStruct255.aux_lem_26060 {P : ℕ → Prop} {A B : AuxNs588.{u}}
    (hs : AuxStruct255 P A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toAuxStruct71.length) :
    schemeSheafDef_59 T.base ((A T).toAuxStruct71.auxDef_136 t) ((A T).ideal t) T.mult
      ((A T).iUnionDef_4 t) ((A T).toAuxStruct71.center t) :=
  ⟨(A T).schemeDef_142 t, hs.cert T hV hP t ht⟩

end AuxNs6572
