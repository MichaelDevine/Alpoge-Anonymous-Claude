import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_165 {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem comap_eq_of_scheme_sheaf_lem_136 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem list_comap_eq_of_scheme_lem {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_165]

private theorem list_comap_eq_of_scheme_lem_12 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_136]

private theorem eq_of_scheme_lem_202 {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem comap_eq_of_scheme_lem_16 {X : Scheme.{u}} {d d' : AuxStruct155 X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (comap_eq_of_scheme_sheaf_lem_165 hobj _).symm

private theorem eq_of_scheme_lem_316 {X : Scheme.{u}} {d d' : AuxStruct155 X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem eq_of_scheme_lem_434 {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (aux_sym_8999 : B = B'') (hi1 : A = A'')
    (aux_sym_5242 : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom aux_sym_8999 = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at aux_sym_5242 L ⊢
  exact L.symm.trans aux_sym_5242.symm

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure AuxNs342 (s t : AuxNs3839 p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  aux_sym_1556 : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem AuxNs342.aux_sym_169 (s : AuxNs3839 p I m E) : s.AuxNs342 s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (comap_eq_of_scheme_sheaf_lem_165 _ _).symm
  · intro i hi
    exact (list_comap_eq_of_scheme_lem _ _).symm
  · intro i hi
    exact (comap_eq_of_scheme_sheaf_lem_165 _ _).symm
  · intro i hi
    simp

theorem AuxNs342.trans {s t r : AuxNs3839 p I m E} (h : s.AuxNs342 t)
    (h' : t.AuxNs342 r) : s.AuxNs342 r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), comap_eq_of_scheme_sheaf_lem_136]
  · intro i hi
    rw [h.aux_sym_1556 i hi, h'.aux_sym_1556 i (hi.trans hlen), list_comap_eq_of_scheme_lem_12]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), comap_eq_of_scheme_sheaf_lem_136]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem aux_lem_23045 (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u}) : s.AuxNs342 (s.auxDef_279 t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.auxDef_279 t hinv).obj i := fun i hi =>
    (s.aux_eq_lem_461 t hinv hi).symm
  have aux_sym_7917 : (s.auxDef_279 t hinv).toAuxStruct155 = s.auxDef_13977 t := s.aux_eq_lem_3438 t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AuxNs3839.aux_lem_27339]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.auxDef_279 t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.aux_eq_lem_6233 t hinv i]
      exact s.aux_eq_lem_1296 t hi
    exact eq_of_scheme_lem_202 (s.proj i) ((s.auxDef_279 t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.auxDef_279 t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.aux_eq_lem_15965 t hinv i]
      exact s.comap_eq_lem_27 t hi
    rw [key, comap_eq_of_scheme_sheaf_lem_136, comap_eq_of_scheme_sheaf_lem_165]
  · intro i hi
    have key : (s.auxDef_279 t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.aux_eq_lem_501 t hinv i]
      exact s.comap_lem_21 t hi
    rw [key, list_comap_eq_of_scheme_lem_12, list_comap_eq_of_scheme_lem]
  · intro i hi
    rw [comap_eq_of_scheme_lem_16 aux_sym_7917 i (congrArg (fun d => AuxStruct155.obj d i) aux_sym_7917),
      s.comap_lem_16 t hi, comap_eq_of_scheme_sheaf_lem_136, comap_eq_of_scheme_sheaf_lem_136, comap_eq_of_scheme_sheaf_lem_165]
  · intro i hi
    have c0 : (s.auxDef_279 t hinv).obj i = (s.auxDef_13977 t).obj i :=
      congrArg (fun d => AuxStruct155.obj d i) aux_sym_7917
    have c1 : (s.auxDef_279 t hinv).obj (i + 1) = (s.auxDef_13977 t).obj (i + 1) :=
      congrArg (fun d => AuxStruct155.obj d (i + 1)) aux_sym_7917
    exact eq_of_scheme_lem_434 (s.map i) ((s.auxDef_279 t hinv).map i) ((s.auxDef_13977 t).map i)
      c0 c1 _ _ _ _ (eq_of_scheme_lem_316 aux_sym_7917 i c0 c1) (s.aux_lem_948 t hi)

end AuxNs3839

section Invariants

def sheafDef_22 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  sheafListDef_9 (s.boundary s.length) (s.ideal s.length)

def auxDef_8301 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : ℕ :=
  sheafDef_11 (sheafDef_22 T s)

def auxDef_10548 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ auxDef_8301 T s ∧
    (aux_sym_2398 (sheafDef_22 T s) (auxDef_8301 T s)).Nonempty

theorem aux_iff_lem_325 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    auxDef_10548 T s ↔
      T.mult ≤ auxDef_8301 T s ∧
        (aux_sym_2398 (sheafDef_22 T s) (auxDef_8301 T s)).Nonempty :=
  Iff.rfl

def aux_sym_8295 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : ℕ :=
  sheafDef_16 (sheafDef_22 T s) (aux_sym_2398 (s.ideal s.length) T.mult)

def auxDef_5721 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : Prop :=
  1 ≤ aux_sym_8295 T s

theorem aux_iff_lem_311 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    auxDef_5721 T s ↔ 1 ≤ aux_sym_8295 T s :=
  Iff.rfl

def sheafDef_14 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  sheafDef_22 T s ^ T.mult ⊔ s.ideal s.length ^ aux_sym_8295 T s

theorem eq_of_sheaf_lem_21 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (sheafDef_13 T s J μ).dim = schemeDef_59 (s.obj s.length) :=
  rfl

end Invariants

section Call

def sheafDef_3 (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (sheafDef_13 T s J μ).dim ≤ T.dim) :
    AuxNs4161 (s.proj s.length ≫ T.aux_sym_535) J μ (s.boundary s.length) :=
  rc (sheafDef_13 T s J μ) hd

theorem eq_of_sheaf_lem_47 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (sheafDef_13 T s J μ).dim ≤ T.dim) :
    sheafDef_19 hinv T rc s J μ = sheafDef_5 hinv s J μ (sheafDef_3 T rc s J μ hd) := by
  unfold sheafDef_19 sheafDef_3
  rw [dif_pos hd]

theorem eq_of_sheaf_lem_12 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (sheafDef_13 T s J μ).dim ≤ T.dim) :
    sheafDef_19 hinv T rc s J μ = s := by
  unfold sheafDef_19
  rw [dif_neg hd]

theorem of_sheaf_lem_4 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (sheafDef_13 T s J μ).dim ≤ T.dim)
    (hm : (AuxNs3839.aux_decl_829 (sheafDef_3 T rc s J μ hd)).toAuxStruct155.AuxNs5738
      (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length)) :
    sheafDef_19 hinv T rc s J μ =
      s.auxDef_279
        ((AuxNs3839.aux_decl_829 (sheafDef_3 T rc s J μ hd)).toAuxStruct155.schemeSheafListDef_44
          (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : sheafOptionDef s J μ (sheafDef_3 T rc s J μ hd) =
      some ((AuxNs3839.aux_decl_829 (sheafDef_3 T rc s J μ hd)).toAuxStruct155.schemeSheafListDef_44
        (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold sheafOptionDef
    exact dif_pos hm
  rw [eq_of_sheaf_lem_47 hinv T rc s J μ hd]
  unfold sheafDef_5
  rw [hr]

end Call

section AuxNs3501

variable (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
  (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)

def auxDef_12498 (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  sheafDef_19 hinv T rc s (sheafDef_22 T s) (auxDef_8301 T s)

def auxDef_3090 (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  sheafDef_19 hinv T rc s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)

theorem aux_eq_lem_4349 :
    auxDef_11941 hinv T rc 0 = schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary :=
  rfl

theorem aux_eq_lem_9375 (f : ℕ) (h : auxDef_10548 T (auxDef_11941 hinv T rc f)) :
    auxDef_11941 hinv T rc (f + 1) = auxDef_12498 hinv T rc (auxDef_11941 hinv T rc f) := by
  rw [auxDef_11941]
  exact if_pos h

theorem aux_eq_lem_1470 (f : ℕ) (h : ¬ auxDef_10548 T (auxDef_11941 hinv T rc f)) :
    auxDef_11941 hinv T rc (f + 1) = auxDef_11941 hinv T rc f := by
  rw [auxDef_11941]
  exact if_neg h

theorem aux_le_lem_4463 (f : ℕ) (h : ¬ auxDef_10548 T (auxDef_11941 hinv T rc f)) :
    ∀ g, f ≤ g → auxDef_11941 hinv T rc g = auxDef_11941 hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ auxDef_10548 T (auxDef_11941 hinv T rc n) := by
      rw [ih]
      exact h
    rw [aux_eq_lem_1470 hinv T rc n hn']
    exact ih

theorem aux_le_lem_694 (F : ℕ)
    (h : ∃ f ≤ F, ¬ auxDef_10548 T (auxDef_11941 hinv T rc f)) :
    ∀ g, F ≤ g → auxDef_11941 hinv T rc g = auxDef_11941 hinv T rc F := by
  obtain ⟨f, h_step_20863, hf⟩ := h
  intro g hg
  have key := aux_le_lem_4463 hinv T rc f hf
  rw [key g (h_step_20863.trans hg), key F h_step_20863]

theorem aux_lem_8344 :
    aux_sym_3614 hinv T rc =
      auxDef_11941 hinv T rc (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) :=
  rfl

theorem aux_eq_lem_11279 (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    auxDef_14133 hinv T rc s₀ 0 = s₀ :=
  rfl

theorem aux_lem_18106 (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (f : ℕ) (h : auxDef_5721 T (auxDef_14133 hinv T rc s₀ f)) :
    auxDef_14133 hinv T rc s₀ (f + 1) =
      auxDef_3090 hinv T rc (auxDef_14133 hinv T rc s₀ f) := by
  rw [auxDef_14133]
  exact if_pos h

theorem aux_eq_lem_9774
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ auxDef_5721 T (auxDef_14133 hinv T rc s₀ f)) :
    auxDef_14133 hinv T rc s₀ (f + 1) = auxDef_14133 hinv T rc s₀ f := by
  rw [auxDef_14133]
  exact if_neg h

theorem aux_le_lem_2527
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ auxDef_5721 T (auxDef_14133 hinv T rc s₀ f)) :
    ∀ g, f ≤ g → auxDef_14133 hinv T rc s₀ g = auxDef_14133 hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ auxDef_5721 T (auxDef_14133 hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [aux_eq_lem_9774 hinv T rc s₀ n hn']
    exact ih

theorem aux_le_lem_3321
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ auxDef_5721 T (auxDef_14133 hinv T rc s₀ f)) :
    ∀ g, F ≤ g → auxDef_14133 hinv T rc s₀ g = auxDef_14133 hinv T rc s₀ F := by
  obtain ⟨f, h_step_20863, hf⟩ := h
  intro g hg
  have key := aux_le_lem_2527 hinv T rc s₀ f hf
  rw [key g (h_step_20863.trans hg), key F h_step_20863]

theorem aux_lem_32024 :
    auxDef_11198 hinv T rc =
      auxDef_14133 hinv T rc (aux_sym_3614 hinv T rc)
        (aux_sym_8295 T (aux_sym_3614 hinv T rc) + 1) :=
  rfl

theorem aux_lem_20601 :
    auxDef_6762 hinv T rc =
      (auxDef_11198 hinv T rc).auxDef_279
        (AuxNs3839.aux_decl_829
          (auxDef_8669 hinv
            (sheafDef_13 T (auxDef_11198 hinv T rc)
              ((auxDef_11198 hinv T rc).ideal (auxDef_11198 hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem aux_eq_lem_6294 (h : (aux_sym_2398 T.ideal T.mult).Nonempty) :
    auxDef_7918 hinv T rc = (auxDef_6762 hinv T rc).auxDef_2183 := by
  unfold auxDef_7918
  rw [if_neg h.ne_empty]

end AuxNs3501

end AuxNs6572

end
