import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

instance h_step_34925 (S : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.aux_sym_5623.isoZero.inv) :=
  inferInstance

def auxDef_7032 (T : AuxNs3914 k Y aux_sym_9633) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.schemeDef_137 s ⟶ T.schemeDef_44 i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.schemeDef_137 hs) ≫
          (coprod.inr : T.schemeDef_137 i ⟶ T.schemeDef_44 i ⨿ T.schemeDef_137 i)
      else
        auxDef_7032 T s i (by omega) ≫
          (coprod.inl : T.schemeDef_44 i ⟶ T.schemeDef_44 i ⨿ T.schemeDef_137 i)

variable (S : AuxNs3914 k Y aux_sym_9633)

def auxDef_5199 {a b : ℕ} (h : a ≤ b) : S.schemeDef_270 b ⟶ S.schemeDef_270 a :=
  Nat.leRec (motive := fun n _ => S.schemeDef_270 n ⟶ S.schemeDef_270 a)
    (𝟙 (S.schemeDef_270 a)) (fun n _ f => S.auxDef_9120 n ≫ f) h

@[simp] theorem aux_eq_lem_13291 (a : ℕ) :
    S.auxDef_5199 (le_refl a) = 𝟙 (S.schemeDef_270 a) := by
  exact Nat.leRec_self ..

private theorem aux_eq_lem_10730 (T : AuxNs3914 k Y aux_sym_9633) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.auxDef_5199 h' = T.auxDef_9120 b ≫ T.auxDef_5199 h := by
  exact Nat.leRec_succ ..

theorem aux_eq_lem_15968 {a b : ℕ} (h : a ≤ b) :
    S.auxDef_5199 h ≫ S.auxDef_6486 a = S.auxDef_6486 b ≫ S.aux_sym_5623.aux_decl_44 h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.auxDef_5199 (Nat.le_refl a) = 𝟙 (S.schemeDef_270 a) := by
        simp [AuxNs3914.auxDef_5199, Nat.leRec_self]
      have e2 : S.aux_sym_5623.aux_decl_44 (Nat.le_refl a) = 𝟙 (S.aux_sym_5623.auxDef_136 a) := by
        simp [AuxStruct71.aux_eq_lem_11837]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.auxDef_5199 (Nat.le_succ_of_le hb) = S.auxDef_9120 b ≫ S.auxDef_5199 hb :=
        aux_eq_lem_10730 S hb
      have e2 : S.aux_sym_5623.aux_decl_44 (Nat.le_succ_of_le hb)
          = S.aux_sym_5623.aux_sym_1013 b ≫ S.aux_sym_5623.aux_decl_44 hb := by
        rw [AuxStruct71.aux_eq_lem_9810]
        exact (AuxStruct71.aux_eq_lem_9867 S.aux_sym_5623 hb (Nat.le_succ b)).symm
      have aux_sym_7858 : S.auxDef_9120 b ≫ S.auxDef_6486 b
          = S.auxDef_6486 (b + 1) ≫ S.aux_sym_5623.aux_sym_1013 b := S.aux_eq_lem_12530 b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, aux_sym_7858]
      simp only [Category.assoc]

theorem aux_eq_lem_593 {a b : ℕ} (h : a ≤ b) :
    S.auxDef_5199 (h.trans (Nat.le_succ b)) = S.auxDef_9120 b ≫ S.auxDef_5199 h := by
  simp [auxDef_5199, Nat.leRec_succ, h]

theorem aux_eq_lem_12473 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.auxDef_5199 hbc ≫ S.auxDef_5199 hab = S.auxDef_5199 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.schemeDef_270 b ⟶ S.schemeDef_270 b => f ≫ S.auxDef_5199 hab)
        (S.aux_eq_lem_13291 b)).trans (Category.id_comp _)
  | succ n aux_sym_9715 ih =>
      rw [aux_eq_lem_10730 S aux_sym_9715, aux_eq_lem_10730 S (hab.trans aux_sym_9715),
        Category.assoc, ih]

private theorem eq_of_scheme_lem_216 {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem eq_of_scheme_lem_518 {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := eq_of_scheme_lem_216 (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem eq_of_scheme_lem_510 {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem aux_eq_lem_10870 :
    ∃ e : S.schemeDef_270 0 ≅ Y, e.hom ≫ S.emb = S.auxDef_6486 0 ≫ S.aux_sym_5623.isoZero.hom := by
  obtain ⟨e, he⟩ := eq_of_scheme_lem_518 (A := S.schemeDef_270 0)
    (B := S.schemeDef_44 0) (Z := Y) initialIsInitial S.auxDef_9786
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom ≫
          (S.emb ≫ S.aux_sym_5623.isoZero.inv)) ≫ S.aux_sym_5623.isoZero.hom :=
        (eq_of_scheme_lem_510 (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0)
          S.auxDef_9786.hom S.emb S.aux_sym_5623.isoZero).symm
    _ = S.auxDef_6486 0 ≫ S.aux_sym_5623.isoZero.hom :=
        congrArg (fun t => t ≫ S.aux_sym_5623.isoZero.hom) S.aux_eq_lem_14300

def auxDef_11756 : S.schemeDef_270 0 ≅ Y := S.aux_eq_lem_10870.choose

theorem aux_eq_lem_4624 :
    S.auxDef_11756.hom ≫ S.emb = S.auxDef_6486 0 ≫ S.aux_sym_5623.isoZero.hom :=
  S.aux_eq_lem_10870.choose_spec

theorem aux_eq_lem_2975 :
    S.auxDef_11756.inv ≫ S.auxDef_6486 0 = S.emb ≫ S.aux_sym_5623.isoZero.inv := by
  have h : S.auxDef_11756.hom ≫ S.emb = S.auxDef_6486 0 ≫ S.aux_sym_5623.isoZero.hom :=
    S.aux_eq_lem_4624
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem aux_lem_9766 :
    S.auxDef_9786.inv =
      S.auxDef_11756.inv ≫ (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) := by
  have h2 : S.auxDef_11756.hom ≫ (S.emb ≫ S.aux_sym_5623.isoZero.inv) = S.auxDef_6486 0 := by
    rw [← Category.assoc, S.aux_eq_lem_4624, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom =
      S.auxDef_11756.hom := by
    refine (cancel_mono (S.emb ≫ S.aux_sym_5623.isoZero.inv)).mp ?_
    rw [Category.assoc, S.aux_eq_lem_14300, h2]
  refine (cancel_mono S.auxDef_9786.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem aux_lem_14827 :
    (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom =
      S.auxDef_11756.hom := by
  have h : S.auxDef_11756.hom ≫ S.auxDef_9786.inv =
      (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) := by
    rw [S.aux_lem_9766, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def auxDef_8812 (i : ℕ) : S.schemeDef_270 i ⟶ Y :=
  S.auxDef_5199 (Nat.zero_le i) ≫ S.auxDef_11756.hom

theorem aux_eq_lem_5417 (i : ℕ) :
    S.auxDef_8812 i ≫ S.emb = S.auxDef_6486 i ≫ S.aux_sym_5623.aux_sym_535 i := by
  have h1 : S.auxDef_8812 i = S.auxDef_5199 (Nat.zero_le i) ≫ S.auxDef_11756.hom := rfl
  have h2 : S.aux_sym_5623.aux_sym_535 i
      = S.aux_sym_5623.aux_decl_44 (Nat.zero_le i) ≫ S.aux_sym_5623.isoZero.hom :=
    AuxStruct71.aux_eq_lem_8889 S.aux_sym_5623 i
  rw [h1, Category.assoc, S.aux_eq_lem_4624, ← Category.assoc,
    S.aux_eq_lem_15968 (Nat.zero_le i), Category.assoc, h2]

theorem aux_eq_lem_1922 : S.auxDef_8812 0 = S.auxDef_11756.hom := by
  have h : S.auxDef_5199 (Nat.zero_le 0) = 𝟙 (S.schemeDef_270 0) := S.aux_eq_lem_13291 0
  show S.auxDef_5199 (Nat.zero_le 0) ≫ S.auxDef_11756.hom = S.auxDef_11756.hom
  rw [h, Category.id_comp]

theorem aux_eq_lem_4097 (i : ℕ) :
    S.auxDef_8812 (i + 1) = S.auxDef_9120 i ≫ S.auxDef_8812 i := by
  have h : S.auxDef_5199 (Nat.zero_le (i + 1)) = S.auxDef_9120 i ≫ S.auxDef_5199 (Nat.zero_le i) :=
    aux_eq_lem_10730 S (Nat.zero_le i)
  show S.auxDef_5199 (Nat.zero_le (i + 1)) ≫ S.auxDef_11756.hom
      = S.auxDef_9120 i ≫ (S.auxDef_5199 (Nat.zero_le i) ≫ S.auxDef_11756.hom)
  rw [h, Category.assoc]

theorem aux_eq_lem_7755 {a b : ℕ} (h : a ≤ b) :
    S.auxDef_5199 h ≫ S.auxDef_8812 a = S.auxDef_8812 b := by
  calc S.auxDef_5199 h ≫ S.auxDef_8812 a
      = (S.auxDef_5199 h ≫ S.auxDef_5199 (Nat.zero_le a)) ≫ S.auxDef_11756.hom :=
        (Category.assoc _ _ _).symm
    _ = S.auxDef_5199 (Nat.zero_le b) ≫ S.auxDef_11756.hom :=
        congrArg (fun t : S.schemeDef_270 b ⟶ S.schemeDef_270 0 => t ≫ S.auxDef_11756.hom)
          (S.aux_eq_lem_12473 (Nat.zero_le a) h)
    _ = S.auxDef_8812 b := rfl

def auxDef_11066 (i : ℕ) : S.schemeDef_44 i ⟶ S.schemeDef_44 (i + 1) :=
  (coprod.inl : S.schemeDef_44 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i)

theorem aux_eq_lem_10885 (i : ℕ) :
    S.auxDef_11066 i = (coprod.inl : S.schemeDef_44 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i) :=
  rfl

theorem aux_lem_5279 (i : ℕ) :
    S.auxDef_11066 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i =
      (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) :=
  S.aux_lem_9839 i

theorem of_scheme_lem_484 (i : ℕ) {T : Scheme.{u}}
    (g : S.schemeDef_216 i ⟶ T) :
    S.auxDef_11066 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i ≫ g =
      (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫ g := by
  have h : S.auxDef_11066 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
      S.aux_sym_275 i = (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) :=
    S.aux_lem_5279 i
  calc S.auxDef_11066 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i ≫ g
      = (S.auxDef_11066 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
          S.aux_sym_275 i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫ g := by rw [h]

def auxDef_5843 (i : ℕ) : S.schemeDef_137 i ⟶ S.schemeDef_44 (i + 1) :=
  (coprod.inr : S.schemeDef_137 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i)

theorem aux_eq_lem_8743 (i : ℕ) :
    S.auxDef_5843 i = (coprod.inr : S.schemeDef_137 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i) :=
  rfl

theorem aux_lem_14131 (i : ℕ) :
    S.auxDef_5843 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i =
      S.auxDef_10336 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) :=
  S.aux_lem_11978 i

theorem of_scheme_lem_24 (i : ℕ) {T : Scheme.{u}}
    (g : S.schemeDef_216 i ⟶ T) :
    S.auxDef_5843 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i ≫ g =
      S.auxDef_10336 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ g := by
  have h : S.auxDef_5843 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
      S.aux_sym_275 i = S.auxDef_10336 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) :=
    S.aux_lem_14131 i
  calc S.auxDef_5843 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
        S.aux_sym_275 i ≫ g
      = (S.auxDef_5843 i ≫ (coprod.inr : S.schemeDef_44 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫
          S.aux_sym_275 i) ≫ g := by simp only [Category.assoc]
    _ = (S.auxDef_10336 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) ≫ g := by rw [h]
    _ = S.auxDef_10336 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ g :=
        Category.assoc _ _ _

theorem eq_of_scheme_lem_465 (i : ℕ) {T : Scheme.{u}}
    {f g : S.schemeDef_44 (i + 1) ⟶ T}
    (hl : S.auxDef_11066 i ≫ f = S.auxDef_11066 i ≫ g)
    (hr : S.auxDef_5843 i ≫ f = S.auxDef_5843 i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem aux_eq_lem_13962 (s i : ℕ) (h : s < i) :
    S.auxDef_7032 s (i + 1) (Nat.lt_succ_of_lt h) = S.auxDef_7032 s i h ≫ S.auxDef_11066 i := by
  have aux_sym_8036 : ¬ (s = i) := by omega
  exact dif_neg aux_sym_8036

theorem aux_eq_lem_13977 (i : ℕ) :
    S.auxDef_7032 i (i + 1) (Nat.lt_succ_self i) = S.auxDef_5843 i := by
  rw [auxDef_7032]
  simp [aux_eq_lem_8743]

private theorem scheme_lt_lem (W : AuxNs3914 k Y aux_sym_9633) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.schemeDef_44 i ⟶ Z),
      (∀ s (hs : s < i), W.auxDef_7032 s i hs ≫ f = W.auxDef_7032 s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.schemeDef_44 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.eq_of_scheme_lem_465 i ?_ ?_
      · refine ih Z (W.auxDef_11066 i ≫ f) (W.auxDef_11066 i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.aux_eq_lem_13962 s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.aux_eq_lem_13977 i] at h
        exact h

theorem eq_of_scheme_lem_181 (i : ℕ) {T : Scheme.{u}} {f g : S.schemeDef_44 i ⟶ T}
    (hf : ∀ s (hs : s < i), S.auxDef_7032 s i hs ≫ f = S.auxDef_7032 s i hs ≫ g) : f = g :=
  scheme_lt_lem S i T f g hf

theorem aux_lem_24138 (i : ℕ) :
    (coprod.inl : S.schemeDef_270 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫ S.aux_sym_275 i =
      S.auxDef_9120 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) :=
  S.aux_lem_14829 i

theorem of_scheme_lem_443 (i : ℕ) {T : Scheme.{u}} (g : S.schemeDef_216 i ⟶ T) :
    (coprod.inl : S.schemeDef_270 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫ S.aux_sym_275 i ≫ g =
      S.auxDef_9120 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ g := by
  rw [← Category.assoc, S.aux_lem_14829 i, Category.assoc]

def auxDef_592 {a b : ℕ} (h : a ≤ b) : S.schemeDef_216 b ⟶ S.schemeDef_216 a :=
  Nat.leRec (motive := fun n _ => S.schemeDef_216 n ⟶ S.schemeDef_216 a)
    (𝟙 (S.schemeDef_216 a)) (fun n _ f => S.aux_sym_275 n ≫ f) h

@[simp] theorem aux_eq_lem_11733 (a : ℕ) :
    S.auxDef_592 (le_refl a) = 𝟙 (S.schemeDef_216 a) := by
  exact Nat.leRec_self ..

theorem aux_eq_lem_13380 {a b : ℕ} (h : a ≤ b) :
    S.auxDef_592 (h.trans (Nat.le_succ b)) = S.aux_sym_275 b ≫ S.auxDef_592 h := by
  simp [auxDef_592, Nat.leRec_succ, h]

private theorem aux_eq_lem_1461 (T : AuxNs3914 k Y aux_sym_9633) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.auxDef_592 h' = T.aux_sym_275 b ≫ T.auxDef_592 h := by
  exact Nat.leRec_succ ..

theorem aux_eq_lem_15957 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.auxDef_592 hbc ≫ S.auxDef_592 hab = S.auxDef_592 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.schemeDef_216 b ⟶ S.schemeDef_216 b => f ≫ S.auxDef_592 hab)
        (S.aux_eq_lem_11733 b)).trans (Category.id_comp _)
  | succ n aux_sym_9715 ih =>
      rw [aux_eq_lem_1461 S aux_sym_9715, aux_eq_lem_1461 S (hab.trans aux_sym_9715),
        Category.assoc, ih]

theorem aux_lem_6375 {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.schemeDef_270 b ⟶ S.schemeDef_216 b) ≫ S.auxDef_592 h =
      S.auxDef_5199 h ≫ (coprod.inl : S.schemeDef_270 a ⟶ S.schemeDef_216 a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.aux_eq_lem_11733 a, S.aux_eq_lem_13291 a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [aux_eq_lem_1461 S hb, aux_eq_lem_10730 S hb,
        ← Category.assoc, S.aux_lem_24138 b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem aux_le_lem_9704 (W : AuxNs3914 k Y aux_sym_9633) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (aux_sym_10975 : a ≤ s) (aux_sym_8090 : s < b),
      W.auxDef_7032 s b aux_sym_8090 ≫ (coprod.inr : W.schemeDef_44 b ⟶ W.schemeDef_216 b) ≫ W.auxDef_592 hab =
        W.auxDef_10336 s ≫ W.auxDef_5199 aux_sym_10975 ≫ (coprod.inl : W.schemeDef_270 a ⟶ W.schemeDef_216 a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ aux_sym_8090 => absurd aux_sym_8090 (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab aux_sym_10975 aux_sym_8090
      by_cases h : s = b
      · subst h
        have hd : W.auxDef_592 hab = W.aux_sym_275 s ≫ W.auxDef_592 aux_sym_10975 := W.aux_eq_lem_13380 aux_sym_10975
        have aux_sym_6822 : W.auxDef_7032 s (s + 1) aux_sym_8090 = W.auxDef_5843 s := W.aux_eq_lem_13977 s
        rw [aux_sym_6822, hd, W.of_scheme_lem_24 s (W.auxDef_592 aux_sym_10975),
          W.aux_lem_6375 aux_sym_10975]
      · have h_step_14982 : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp aux_sym_8090) h
        have hab' : a ≤ b := aux_sym_10975.trans h_step_14982.le
        have hd : W.auxDef_592 hab = W.aux_sym_275 b ≫ W.auxDef_592 hab' := W.aux_eq_lem_13380 hab'
        have hf : W.auxDef_7032 s (b + 1) aux_sym_8090 = W.auxDef_7032 s b h_step_14982 ≫ W.auxDef_11066 b :=
          W.aux_eq_lem_13962 s b h_step_14982
        rw [hf, hd, Category.assoc,
          W.of_scheme_lem_484 b (W.auxDef_592 hab')]
        exact ih a s hab' aux_sym_10975 h_step_14982

theorem aux_lem_29080 {a b s : ℕ} (hab : a ≤ b) (aux_sym_10975 : a ≤ s) (aux_sym_8090 : s < b) :
    S.auxDef_7032 s b aux_sym_8090 ≫ (coprod.inr : S.schemeDef_44 b ⟶ S.schemeDef_216 b) ≫ S.auxDef_592 hab =
      S.auxDef_10336 s ≫ S.auxDef_5199 aux_sym_10975 ≫ (coprod.inl : S.schemeDef_270 a ⟶ S.schemeDef_216 a) :=
  aux_le_lem_9704 S b a s hab aux_sym_10975 aux_sym_8090

def auxDef_7067 {a b : ℕ} (h : a ≤ b) : S.schemeDef_44 a ⟶ S.schemeDef_44 b :=
  Nat.leRec (motive := fun n _ => S.schemeDef_44 a ⟶ S.schemeDef_44 n)
    (𝟙 (S.schemeDef_44 a)) (fun n _ f => f ≫ S.auxDef_11066 n) h

@[simp] theorem aux_eq_lem_12476 (a : ℕ) :
    S.auxDef_7067 (le_refl a) = 𝟙 (S.schemeDef_44 a) := by
  exact Nat.leRec_self ..

theorem aux_eq_lem_7935 {a b : ℕ} (h : a ≤ b) :
    S.auxDef_7067 (h.trans (Nat.le_succ b)) = S.auxDef_7067 h ≫ S.auxDef_11066 b := by
  exact Nat.leRec_succ ..

private theorem aux_eq_lem_16260 (T : AuxNs3914 k Y aux_sym_9633) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.auxDef_7067 h' = T.auxDef_7067 h ≫ T.auxDef_11066 b := by
  exact Nat.leRec_succ ..

theorem aux_eq_lem_5315 {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.auxDef_7032 s a hsa ≫ S.auxDef_7067 hab = S.auxDef_7032 s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.schemeDef_44 a ⟶ S.schemeDef_44 a => S.auxDef_7032 s a hsa ≫ t)
          (S.aux_eq_lem_12476 a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.auxDef_7067 (Nat.le_succ_of_le hb) = S.auxDef_7067 hb ≫ S.auxDef_11066 b :=
        aux_eq_lem_16260 S hb
      calc S.auxDef_7032 s a hsa ≫ S.auxDef_7067 (Nat.le_succ_of_le hb)
          = S.auxDef_7032 s a hsa ≫ (S.auxDef_7067 hb ≫ S.auxDef_11066 b) :=
            congrArg
              (fun t : S.schemeDef_44 a ⟶ S.schemeDef_44 (b + 1) => S.auxDef_7032 s a hsa ≫ t) h1
        _ = (S.auxDef_7032 s a hsa ≫ S.auxDef_7067 hb) ≫ S.auxDef_11066 b :=
            (Category.assoc _ _ _).symm
        _ = S.auxDef_7032 s b (lt_of_lt_of_le hsa hb) ≫ S.auxDef_11066 b :=
            congrArg (fun t : S.schemeDef_137 s ⟶ S.schemeDef_44 b => t ≫ S.auxDef_11066 b) ih
        _ = S.auxDef_7032 s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.aux_eq_lem_13962 s b (lt_of_lt_of_le hsa hb)).symm

theorem aux_lem_15928 {a b : ℕ} (hab : a ≤ b) :
    S.auxDef_7067 hab ≫ (coprod.inr : S.schemeDef_44 b ⟶ S.schemeDef_216 b) ≫ S.auxDef_592 hab =
      (coprod.inr : S.schemeDef_44 a ⟶ S.schemeDef_216 a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.aux_eq_lem_12476 a, S.aux_eq_lem_11733 a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [aux_eq_lem_16260 S hb, aux_eq_lem_1461 S hb, Category.assoc,
        S.of_scheme_lem_484 b (S.auxDef_592 hb), ih]

theorem aux_le_lem_8069 (i : ℕ) :
    S.sheafComapDef_4 i ≤ S.schemeSheafComapDef_16 i := by
  have h : S.schemeSheafComapDef_16 i =
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).map (S.auxDef_12812 i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem eq_of_scheme_lem_9 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem aux_subset_lem_92 (i : ℕ) :
    ((S.schemeSheafComapDef_16 i).support : Set ↥(S.schemeDef_270 i)) ⊆
      ⇑(S.auxDef_6486 i).base ⁻¹' ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
  have h1 : (S.sheafDef_18 i).comap (S.auxDef_6486 i) ≤ S.schemeSheafComapDef_16 i :=
    S.aux_le_lem_8069 i
  have h2 : S.sheafDef_18 i ≤ (S.schemeSheafComapDef_16 i).map (S.auxDef_6486 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.schemeSheafComapDef_16 i).subschemeMap (S.sheafDef_18 i) (S.auxDef_6486 i) h2 ≫
        (S.sheafDef_18 i).subschemeι =
      (S.schemeSheafComapDef_16 i).subschemeι ≫ S.auxDef_6486 i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.schemeSheafComapDef_16 i).subschemeMap (S.sheafDef_18 i) (S.auxDef_6486 i) h2 ≫
        (S.sheafDef_18 i).subschemeι).base z =
      ⇑((S.schemeSheafComapDef_16 i).subschemeι ≫ S.auxDef_6486 i).base z := by
    rw [hu]
  rw [eq_of_scheme_lem_9, eq_of_scheme_lem_9] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

theorem aux_eq_lem_9219 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) (i : ℕ) :
    (S.auxDef_5174 h).aux_sym_1013 i = S.aux_sym_275 i := by
  have h1 : (S.auxDef_5174 h).aux_sym_1013 i = (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ i) :=
    AuxStruct71.aux_eq_lem_9810 (S.auxDef_5174 h) i
  have h2 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ i)
      = (S.auxDef_5174 h).aux_sym_8097.map (homOfLE (Nat.le_succ i)).op :=
    AuxStruct71.aux_eq_lem_11837 (S.auxDef_5174 h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.aux_eq_lem_7515 i

theorem aux_eq_lem_10910 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) {a b : ℕ}
    (hab : a ≤ b) : (S.auxDef_5174 h).aux_decl_44 hab = S.auxDef_592 hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_refl a) = 𝟙 ((S.auxDef_5174 h).aux_sym_8097.obj (op a)) :=
        (AuxStruct71.aux_eq_lem_11837 (S.auxDef_5174 h) (Nat.le_refl a)).trans
          ((S.auxDef_5174 h).aux_sym_8097.map_id (op a))
      exact h1.trans (S.aux_eq_lem_11733 a).symm
  | succ b hb ih =>
      have e1 : (S.auxDef_5174 h).aux_decl_44 (hb.trans (Nat.le_succ b))
          = (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ b) ≫ (S.auxDef_5174 h).aux_decl_44 hb :=
        (AuxStruct71.aux_eq_lem_9867 (S.auxDef_5174 h) hb (Nat.le_succ b)).symm
      have e2 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ b) = S.aux_sym_275 b :=
        (AuxStruct71.aux_eq_lem_9810 (S.auxDef_5174 h) b).symm.trans (aux_eq_lem_9219 S h b)
      have aux_sym_7858 : S.auxDef_592 (hb.trans (Nat.le_succ b)) = S.aux_sym_275 b ≫ S.auxDef_592 hb :=
        S.aux_eq_lem_13380 hb
      have aux_sym_755 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ b) ≫ (S.auxDef_5174 h).aux_decl_44 hb
          = S.aux_sym_275 b ≫ S.auxDef_592 hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans aux_sym_755).trans aux_sym_7858.symm

theorem aux_lem_10210 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065)
    (s i : ℕ) (hs : s < i) :
    S.auxDef_7032 s i hs ≫ (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫
        (S.auxDef_5174 h).aux_sym_535 i =
      S.auxDef_10336 s ≫ S.auxDef_8812 s := by
  have h_step_7145 : (S.auxDef_5174 h).aux_decl_44 (Nat.zero_le i) = S.auxDef_592 (Nat.zero_le i) :=
    aux_eq_lem_10910 S h (Nat.zero_le i)
  have h_step_9727 : (S.auxDef_5174 h).aux_sym_535 i
      = S.auxDef_592 (Nat.zero_le i) ≫ S.auxDef_9786.hom :=
    Eq.trans (AuxStruct71.aux_eq_lem_8889 (S.auxDef_5174 h) i)
      (congrArg (fun t : S.schemeDef_216 i ⟶ S.schemeDef_216 0 => t ≫ S.auxDef_9786.hom) h_step_7145)
  have h_step_2030 := S.aux_lem_29080 (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.auxDef_7032 s i hs ≫ (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫
        (S.auxDef_5174 h).aux_sym_535 i
      = (S.auxDef_7032 s i hs ≫ (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫
          S.auxDef_592 (Nat.zero_le i)) ≫ S.auxDef_9786.hom := by
        rw [h_step_9727]; simp only [Category.assoc]
    _ = (S.auxDef_10336 s ≫ S.auxDef_5199 (Nat.zero_le s) ≫
          (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0)) ≫ S.auxDef_9786.hom := by
        rw [h_step_2030]
    _ = S.auxDef_10336 s ≫ S.auxDef_5199 (Nat.zero_le s) ≫
          ((coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom) := by
        simp only [Category.assoc]
    _ = S.auxDef_10336 s ≫ S.auxDef_5199 (Nat.zero_le s) ≫ S.auxDef_11756.hom := by
        rw [S.aux_lem_14827]
    _ = S.auxDef_10336 s ≫ S.auxDef_8812 s := rfl

theorem aux_lem_7437 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) (i : ℕ) :
    (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ (S.auxDef_5174 h).aux_sym_535 i =
      S.auxDef_8812 i := by
  have h_step_7145 : (S.auxDef_5174 h).aux_decl_44 (Nat.zero_le i) = S.auxDef_592 (Nat.zero_le i) :=
    aux_eq_lem_10910 S h (Nat.zero_le i)
  have h_step_9727 : (S.auxDef_5174 h).aux_sym_535 i
      = S.auxDef_592 (Nat.zero_le i) ≫ S.auxDef_9786.hom :=
    Eq.trans (AuxStruct71.aux_eq_lem_8889 (S.auxDef_5174 h) i)
      (congrArg (fun t : S.schemeDef_216 i ⟶ S.schemeDef_216 0 => t ≫ S.auxDef_9786.hom) h_step_7145)
  calc (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ (S.auxDef_5174 h).aux_sym_535 i
      = ((coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ S.auxDef_592 (Nat.zero_le i)) ≫
          S.auxDef_9786.hom := by
        rw [h_step_9727]; simp only [Category.assoc]
    _ = (S.auxDef_5199 (Nat.zero_le i) ≫ (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0)) ≫
          S.auxDef_9786.hom := by
        rw [S.aux_lem_6375 (Nat.zero_le i)]
    _ = S.auxDef_5199 (Nat.zero_le i) ≫
          ((coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom) :=
        Category.assoc _ _ _
    _ = S.auxDef_5199 (Nat.zero_le i) ≫ S.auxDef_11756.hom := by
        rw [S.aux_lem_14827]
    _ = S.auxDef_8812 i := rfl

end AuxNs6572

end
