import Mathlib
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs4521 (k : Type u) [Field k] where
  aux_sym_7690 : Scheme.{u}
  ideal : aux_sym_7690.IdealSheafData
  boundary : List aux_sym_7690.IdealSheafData
  aux_sym_535 : aux_sym_7690 ⟶ Spec (CommRingCat.of k)
  center : aux_sym_7690.IdealSheafData

private theorem comap_eq_of_scheme_sheaf_lem_151 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace AuxNs4521

variable {k : Type u} [Field k]

def aux_sym_166 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) : AuxNs4521 k where
  aux_sym_7690 := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  aux_sym_535 := e.hom ≫ D.aux_sym_535
  center := D.center.comap e.hom

@[simp]
theorem eq_of_scheme_lem_65 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).aux_sym_7690 = A := rfl

@[simp]
theorem comap_eq_of_scheme_lem_38 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem comap_eq_of_scheme_lem_33 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem eq_of_scheme_lem_331 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).aux_sym_535 = e.hom ≫ D.aux_sym_535 := rfl

@[simp]
theorem comap_eq_of_scheme_lem_15 (D : AuxNs4521 k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).center = D.center.comap e.hom := rfl

private theorem aux_eq_lem_217 {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (AuxNs4521.mk A I B f C : AuxNs4521 K) = AuxNs4521.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem aux_eq_lem_6958 (D : AuxNs4521 k) : D.aux_sym_166 (Iso.refl D.aux_sym_7690) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact aux_eq_lem_217 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end AuxNs4521

def schemeDef_99 {k : Type u} [Field k] (P : AuxNs4521.{u} k → Prop) : Prop :=
  ∀ (D : AuxNs4521.{u} k) (A : Scheme.{u}) (e : A ≅ D.aux_sym_7690), P D → P (D.aux_sym_166 e)

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def aux_sym_8607 (s : AuxNs3839 p I m E) (i : ℕ) : AuxNs4521.{u} k where
  aux_sym_7690 := s.toAuxStruct155.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  aux_sym_535 := s.proj i ≫ p
  center := s.toAuxStruct155.center i

@[simp]
theorem aux_eq_lem_13798 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).aux_sym_7690 = s.toAuxStruct155.obj i := rfl

@[simp]
theorem aux_eq_lem_7743 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).ideal = s.ideal i := rfl

@[simp]
theorem aux_eq_lem_956 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).boundary = s.boundary i := rfl

@[simp]
theorem aux_eq_lem_16188 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).aux_sym_535 = s.proj i ≫ p := rfl

@[simp]
theorem aux_eq_lem_16505 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).center = s.toAuxStruct155.center i := rfl

private theorem eq_of_scheme_sheaf_lem_287 {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : AuxNs3839 q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toAuxStruct155.obj a) (h2 : Z = d.toAuxStruct155.obj b) :
    (d.aux_sym_8607 a).aux_sym_166 (eqToIso h1) = (d.aux_sym_8607 b).aux_sym_166 (eqToIso h2) := by
  subst hab
  rfl

variable (s : AuxNs3839 p I m E)
  (t : AuxNs3839 (s.proj s.toAuxStruct155.length ≫ p) (s.ideal s.toAuxStruct155.length) m
    (s.boundary s.toAuxStruct155.length))

theorem aux_lem_27634 (hinv : SchemeSheafListStruct6.{u}) {i : ℕ} (h : i < s.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).aux_sym_8607 i =
      (s.aux_sym_8607 i).aux_sym_166 (eqToIso (aux_eq_lem_9702 s t (le_of_lt h))) := by
  have hle : i ≤ s.toAuxStruct155.length := le_of_lt h
  have h1 : s.sheafComapDef_12 t i =
      (s.ideal i).comap (eqToHom (aux_eq_lem_9702 s t hle)) :=
    comap_eq_lem_27 s t hle
  have h2 : s.sheafListComapDef_3 t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (aux_eq_lem_9702 s t hle))) :=
    comap_lem_21 s t hle
  have h3 : s.auxDef_10696 t i ≫ p =
      eqToHom (aux_eq_lem_9702 s t hle) ≫ (s.proj i ≫ p) := by
    rw [aux_eq_lem_1296 s t hle, Category.assoc]
  have h4 : (s.auxDef_13977 t).center i =
      (s.toAuxStruct155.center i).comap (eqToHom (aux_eq_lem_9702 s t hle)) :=
    comap_lem_16 s t h
  exact AuxNs4521.aux_eq_lem_217 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem aux_lem_32459 (hinv : SchemeSheafListStruct6.{u}) :
    (s.auxDef_279 t hinv).aux_sym_8607 s.toAuxStruct155.length =
      ((t.aux_sym_8607 0).aux_sym_166 t.toAuxStruct155.isoZero.symm).aux_sym_166
        (eqToIso (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))) := by
  have h1 : s.sheafComapDef_12 t s.toAuxStruct155.length =
      ((t.ideal 0).comap t.toAuxStruct155.isoZero.inv).comap
        (eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))) := by
    rw [comap_eq_lem_27 s t (le_refl s.toAuxStruct155.length), t.aux_sym_3230, comap_eq_of_scheme_sheaf_lem_151]
  have h2 : s.sheafListComapDef_3 t s.toAuxStruct155.length =
      ((t.boundary 0).map (fun J => J.comap t.toAuxStruct155.isoZero.inv)).map
        (fun J => J.comap (eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length)))) := by
    rw [comap_lem_21 s t (le_refl s.toAuxStruct155.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, comap_eq_of_scheme_sheaf_lem_151]
  have h3 : s.auxDef_10696 t s.toAuxStruct155.length ≫ p =
      eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length)) ≫
        (t.toAuxStruct155.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toAuxStruct155.length ≫ p))) := by
    rw [aux_eq_lem_1296 s t (le_refl s.toAuxStruct155.length), t.proj_zero]
    simp
  have h4 : (s.auxDef_13977 t).center s.toAuxStruct155.length =
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv).comap
        (eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))) :=
    comap_lem_48 s t
  exact AuxNs4521.aux_eq_lem_217 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem aux_lem_19963 (hinv : SchemeSheafListStruct6.{u}) {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_279 t hinv).aux_sym_8607 i =
      (t.aux_sym_8607 (i - s.toAuxStruct155.length)).aux_sym_166
        (eqToIso (aux_eq_lem_9295 s t h)) := by
  have h1 : s.sheafComapDef_12 t i =
      (t.ideal (i - s.toAuxStruct155.length)).comap (eqToHom (aux_eq_lem_9295 s t h)) :=
    comap_lem_44 s t h
  have h2 : s.sheafListComapDef_3 t i =
      (t.boundary (i - s.toAuxStruct155.length)).map
        (fun J => J.comap (eqToHom (aux_eq_lem_9295 s t h))) :=
    comap_lem_13 s t h
  have h3 : s.auxDef_10696 t i ≫ p =
      eqToHom (aux_eq_lem_9295 s t h) ≫
        (t.proj (i - s.toAuxStruct155.length) ≫ (s.proj s.toAuxStruct155.length ≫ p)) := by
    rw [aux_lem_3197 s t h]
    simp only [Category.assoc]
  have h4 : (s.auxDef_13977 t).center i =
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length)).comap
        (eqToHom (aux_eq_lem_9295 s t h)) :=
    comap_lem_20 s t h
  exact AuxNs4521.aux_eq_lem_217 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem aux_lem_28720 (hinv : SchemeSheafListStruct6.{u}) (h : 0 < t.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).aux_sym_8607 ((s.auxDef_279 t hinv).toAuxStruct155.length) =
      (t.aux_sym_8607 t.toAuxStruct155.length).aux_sym_166
        (eqToIso (aux_lem_12441 s t h)) := by
  have hgt : s.toAuxStruct155.length < s.toAuxStruct155.length + t.toAuxStruct155.length := by omega
  have key : (s.auxDef_279 t hinv).aux_sym_8607 (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      (t.aux_sym_8607 t.toAuxStruct155.length).aux_sym_166
        (eqToIso (aux_lem_12441 s t h)) := by
    rw [aux_lem_19963 s t hinv hgt]
    exact eq_of_scheme_sheaf_lem_287 t (by omega) _ _
  exact key

theorem aux_lem_3789 (hinv : SchemeSheafListStruct6.{u}) (P : AuxNs4521.{u} k → Prop)
    (hP : schemeDef_99 P)
    (hs : ∀ i < s.toAuxStruct155.length, P (s.aux_sym_8607 i))
    (ht : ∀ i < t.toAuxStruct155.length, P (t.aux_sym_8607 i))
    (i : ℕ) (hi : i < (s.auxDef_279 t hinv).toAuxStruct155.length) :
    P ((s.auxDef_279 t hinv).aux_sym_8607 i) := by
  have hN : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  rcases lt_trichotomy i s.toAuxStruct155.length with hlt | heq | hgt
  · rw [aux_lem_27634 s t hinv hlt]
    exact hP (s.aux_sym_8607 i) _ _ (hs i hlt)
  · subst heq
    rw [aux_lem_32459 s t hinv]
    exact hP _ _ _ (hP (t.aux_sym_8607 0) _ _ (ht 0 (by omega)))
  · rw [aux_lem_19963 s t hinv hgt]
    exact hP (t.aux_sym_8607 (i - s.toAuxStruct155.length)) _ _
      (ht (i - s.toAuxStruct155.length) (by omega))

end AuxNs3839

end AuxNs6572

end
