import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHomEq
import Reductions.Scheme.SchemeSheafList52
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList48
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafList9
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafRingHom7
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

namespace AuxNs6228

def ringHomDef_85 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (AuxNs2495.aux_decl_30 T).base →+* L := f

def ringHomDef_145 (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L]
    (f : A.base →+* L) : (AuxNs3509.auxDef_9862 A aux_sym_6589).base →+* L := f

theorem aux_eq_lem_8515 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535 = AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535 :=
  AuxNs3509.aux_eq_lem_633 T aux_sym_6589

theorem surjective_of_ring_hom_lem (T : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)).flip
    (AuxNs6572.h_step_27570 T.base L f)

theorem eq_of_ring_hom_lem_36 (T : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (h_step_26621 : ∀ y : ↥(T.aux_sym_125 L f).scheme,
      aux_sym_9990 (T.aux_sym_125 L f).ideal y
        = aux_sym_9990 T.ideal ((pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) y))
    (hemp : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    aux_sym_2398 (T.aux_sym_125 L f).ideal T.mult = (∅ : Set ↥(T.aux_sym_125 L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (iff_of_sheaf_lem_16 (T.aux_sym_125 L f).ideal T.mult y).1 hy
  rw [h_step_26621 y] at h1
  have h2 : (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) y ∈ aux_sym_2398 T.ideal T.mult :=
    (iff_of_sheaf_lem_16 T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def ringHomDef_18 : Prop :=
  ∀ (T : AuxNs6492.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.AuxNs91 → (T.aux_sym_125 L f).AuxNs91

def ringHomDef_117 : Prop :=
  ∀ (T : AuxNs6492.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.AuxNs91 → ∀ y : ↥(T.aux_sym_125 L f).scheme,
      aux_sym_9990 (T.aux_sym_125 L f).ideal y
        = aux_sym_9990 T.ideal ((pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) y)

def sheafRingHomComapDef : Prop :=
  ∀ (S : AuxNs6492.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.AuxNs91 → (S.aux_sym_125 L f).AuxNs91 →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
        AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H) →
      AuxNs918 S.aux_sym_535 [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_125 L f).aux_sym_535],
          AuxNs4589 (S.aux_sym_125 L f).base (S.aux_sym_125 L f).aux_sym_535
            (S.aux_sym_125 L f).ideal (S.aux_sym_125 L f).mult
            (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)))) ∧
        AuxNs918 (S.aux_sym_125 L f).aux_sym_535
          [H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))])

private theorem eq_of_scheme_lem_354 {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem eq_of_ring_hom_lem_80 (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
        ≫ AuxNs3509.auxDef_11962 A aux_sym_6589) ≫ A.aux_sym_535
      = pullback.snd (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
        ≫ schemeRingHomDef_25 A.base L f :=
  eq_of_scheme_lem_354
    (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
    (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
    (AuxNs3509.auxDef_11962 A aux_sym_6589)
    A.aux_sym_535
    (pullback.snd (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
    (schemeRingHomDef_25 A.base L f)
    (aux_eq_lem_8515 A aux_sym_6589)
    pullback.condition

def ringHomDef_144 (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).scheme ⟶
      (A.aux_sym_125 L f).scheme :=
  pullback.lift
    (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
        (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
      ≫ AuxNs3509.auxDef_11962 A aux_sym_6589)
    (pullback.snd (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
    (eq_of_ring_hom_lem_80 A aux_sym_6589 L f)

abbrev schemeRingHomDef_18 (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.aux_sym_125 L f).AuxNs91) : Scheme.{u} :=
  pullback (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)

private theorem aux_iff_lem_1075 (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem aux_iff_lem_495 (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem list_eq_of_scheme_sheaf_lem_5 {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 E = List.filter q E := by
  unfold AuxNs6492.schemeSheafListDef_7
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact aux_iff_lem_495 _ _

private theorem list_comap_eq_of_scheme_lem_8 {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem list_comap_eq_of_scheme_lem_11 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (h_step_266 : AuxNs6492.schemeSheafListDef_7 (List.map (fun D => D.comap g) E)
      = AuxNs6492.schemeSheafListDef_7 E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_iff_of_scheme_sheaf_lem_8 g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← list_eq_of_scheme_sheaf_lem_5 hq (List.map (fun D => D.comap g) E),
      ← list_eq_of_scheme_sheaf_lem_5 hq E']
    exact h_step_266
  rw [← h1]
  exact list_comap_eq_of_scheme_lem_8 g p q hpq E

theorem eq_of_sheaf_ring_hom_lem (T : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E') :
    AuxNs2495.aux_decl_30 ((T.aux_sym_125 L f).aux_sym_5079 E')
      = (AuxNs2495.aux_decl_30 T).aux_sym_125 L (ringHomDef_85 T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    surjective_of_ring_hom_lem T L f
  have hb : (AuxNs2495.aux_decl_30 ((T.aux_sym_125 L f).aux_sym_5079 E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
          (AuxNs2495.aux_decl_30 T).boundary := by
    rw [AuxNs2495.aux_ne_lem_35, AuxNs2495.aux_ne_lem_35,
      AuxNs6492.eq_of_sheaf_list_lem_34]
    refine list_comap_eq_of_scheme_lem_11
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) ?_ ?_ ?_
    · intro _
      exact aux_iff_lem_1075 _ _
    · intro _
      exact aux_iff_lem_1075 _ _
    · have h := (AuxNs6492.iff_of_scheme_sheaf_lem_17 ((T.aux_sym_125 L f).boundary) E').mp hE
      rw [AuxNs6492.comap_of_ring_hom_lem_6] at h
      exact h
  exact congrArg (fun E : List (T.aux_sym_125 L f).scheme.IdealSheafData =>
    (T.aux_sym_125 L f).aux_sym_5079 E) hb

private theorem comap_eq_of_scheme_sheaf_lem_117 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem list_comap_eq_of_scheme_lem_2 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D aux_sym_991 ih => simp only [List.map_cons, comap_eq_of_scheme_sheaf_lem_117, ih]

private theorem comap_eq_of_scheme_sheaf_lem_39 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_eq_of_scheme_sheaf_lem_117, comap_eq_of_scheme_sheaf_lem_117, hk]

private theorem list_comap_eq_of_scheme_lem_3 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [list_comap_eq_of_scheme_lem_2, list_comap_eq_of_scheme_lem_2, hk]

private theorem eq_of_scheme_lem_462 {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem eq_of_scheme_lem_203 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem eq_of_scheme_sheaf_lem_185 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    AuxNs6492.mk k Y q I m E = AuxNs6492.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem eq_of_ring_hom_lem_73 (hderiv : schemeSheafRingHomDef.{u})
    (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.aux_sym_125 L f).AuxNs91) :
    (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_1880
        (schemeRingHomDef_18 A aux_sym_6589 L f hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)
          ≫ (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_535)
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))
      = ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_1880
        (schemeRingHomDef_18 A aux_sym_6589 L f hv')
        (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)
          ≫ ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L
              (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_535)
        (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f)) := by
  have hcf : ringHomDef_144 A aux_sym_6589 L f ≫ pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)
      = pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
        ≫ AuxNs3509.auxDef_11962 A aux_sym_6589 := by
    unfold ringHomDef_144
    exact pullback.lift_fst _ _ _
  have hcs : ringHomDef_144 A aux_sym_6589 L f ≫ (A.aux_sym_125 L f).aux_sym_535
      = ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_535 := by
    simp only [AuxNs6492.eq_of_ring_hom_lem_313]
    unfold ringHomDef_144
    exact pullback.lift_snd _ _ _
  have hT : AuxNs3509.auxDef_710 (A.aux_sym_125 L f) hv'
      = (AuxNs3509.auxDef_710 A aux_sym_6589).comap
        (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) := by
    have : CharZero A.base := aux_sym_6589.charZero
    have : AlgebraicGeometry.Smooth A.aux_sym_535 := aux_sym_6589.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.aux_sym_535 := aux_sym_6589.fld_2769
    have : AlgebraicGeometry.Smooth (pullback.snd A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) := hv'.fld_2769
    exact comap_eq_of_scheme_sheaf_lem_138 hderiv A.base L f A.aux_sym_535
      (pullback.snd A.aux_sym_535 (schemeRingHomDef_25 A.base L f))
      (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f))
      (IsPullback.of_hasPullback A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) A.ideal A.mult
  have h_step_2030 :
      pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)
          ≫ AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv'
            ≫ pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)
        = pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)
          ≫ pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
              (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
            ≫ AuxNs3509.auxDef_11962 A aux_sym_6589 :=
    eq_of_scheme_lem_203 _ _ _ _ (ringHomDef_144 A aux_sym_6589 L f) _ _ pullback.condition hcf
  have hI1 : (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').ideal
      = ((AuxNs3509.auxDef_710 A aux_sym_6589).comap
          (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f))).comap
        (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') := by
    rw [AuxNs3509.comap_eq_lem_29, hT]
    exact rfl
  have hI2 : ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).ideal
      = ((AuxNs3509.auxDef_710 A aux_sym_6589).comap (AuxNs3509.auxDef_11962 A aux_sym_6589)).comap
        (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))) := by
    rw [AuxNs6492.comap_of_ring_hom_lem, AuxNs3509.comap_eq_lem_29]
    exact rfl
  have aux_sym_4735 : (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').boundary
      = List.map (fun D => D.comap (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)))
          A.boundary) := by
    rw [AuxNs3509.comap_eq_lem_49, AuxNs6492.comap_of_ring_hom_lem_6]
    exact rfl
  have aux_sym_2947 : ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
              (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))))
        (List.map (fun D => D.comap (AuxNs3509.auxDef_11962 A aux_sym_6589)) A.boundary) := by
    rw [AuxNs6492.comap_of_ring_hom_lem_6, AuxNs3509.comap_eq_lem_49]
    exact rfl
  have aux_sym_4595 :
      pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)
          ≫ (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_535
        = pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)
          ≫ ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L
              (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_535 :=
    eq_of_scheme_lem_462 _ _ _ _ _ _ _
      (AuxNs3509.aux_eq_lem_633 (A.aux_sym_125 L f) hv') hcs pullback.condition
  have aux_sym_10560 :
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').ideal.comap
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f))
        = ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).ideal.comap
          (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)) :=
    comap_eq_of_scheme_sheaf_lem_39 _ _ _ _ _ _ _ _ _ hI1 hI2 h_step_2030
  have aux_sym_7917 :
      List.map
          (fun D => D.comap (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
          (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
          ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).boundary :=
    list_comap_eq_of_scheme_lem_3 _ _ _ _ _ _ _ _ _ aux_sym_4735 aux_sym_2947 h_step_2030
  exact eq_of_scheme_sheaf_lem_185 L (schemeRingHomDef_18 A aux_sym_6589 L f hv') _ _ _ _
    (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').mult _ _ aux_sym_4595 aux_sym_10560 aux_sym_7917

private theorem of_scheme_lem_432 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_of_scheme_lem_7 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem of_scheme_lem_360 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem of_scheme_lem_450 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd h_step_34040 : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : h_step_34040 = snd) (ha : a = a') : CategoryTheory.IsPullback fst h_step_34040 a' b := by
  subst hs
  subst ha
  exact h

private theorem of_ring_hom_lem_187 (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
        (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
      (ringHomDef_144 A aux_sym_6589 L f)
      (AuxNs3509.auxDef_11962 A aux_sym_6589)
      (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) := by
  have hfst : ringHomDef_144 A aux_sym_6589 L f ≫ pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)
      = pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))
        ≫ AuxNs3509.auxDef_11962 A aux_sym_6589 := pullback.lift_fst _ _ _
  have hsnd : ringHomDef_144 A aux_sym_6589 L f ≫ pullback.snd A.aux_sym_535 (schemeRingHomDef_25 A.base L f)
      = pullback.snd (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.aux_sym_535 (schemeRingHomDef_25 A.base L f))
  exact of_scheme_lem_450
    (CategoryTheory.IsPullback.of_hasPullback (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
    hsnd (aux_eq_lem_8515 A aux_sym_6589)

private theorem of_sheaf_lem_35 (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (H : S.scheme.IdealSheafData) (h_step_52795 : AuxNs918 S.aux_sym_535 [H]) :
    (S.aux_sym_5079 [H]).AuxNs91 :=
  ⟨hV.charZero, hV.fld_2769, hV.fld_1223, hV.one_le_mult,
    hV.fld_16, hV.smooth, h_step_52795⟩

private theorem of_scheme_lem_400
    {aux_sym_2281 aux_sym_9382 h_step_47347 h_step_33011 h_step_24310 h_step_20287 : Scheme.{u}}
    (hh : aux_sym_9382 ⟶ aux_sym_2281) (g : h_step_47347 ⟶ aux_sym_2281) (g' : h_step_33011 ⟶ aux_sym_9382) (p : h_step_24310 ⟶ aux_sym_9382) (aux_sym_2443 : h_step_24310 ⟶ h_step_47347)
    (q₁ : h_step_20287 ⟶ h_step_33011) (q₂ : h_step_20287 ⟶ h_step_24310)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (h_step_7063 : AlgebraicGeometry.Surjective g')
    (h_step_50534 : q₁ ≫ g' = q₂ ≫ p) (h_step_49918 : p ≫ hh = aux_sym_2443 ≫ g)
    (u : AuxStruct71 h_step_20287) (aux_sym_1795 : AuxStruct71 h_step_33011) (h_step_54851 : AuxStruct71 h_step_24310) (aux_sym_10768 : AuxStruct71 h_step_47347)
    (dA : AuxStruct71 aux_sym_2281) (h_step_10505 : AuxStruct71 aux_sym_9382)
    (hX : AuxNs1146 q₁ u aux_sym_1795) (hY : AuxNs1146 q₂ u h_step_54851)
    (aux_sym_5944 : AuxNs1146 aux_sym_2443 h_step_54851 aux_sym_10768)
    (h_step_8017 : AuxNs1146 g aux_sym_10768 dA) (h_step_33835 : AuxNs1146 g' aux_sym_1795 h_step_10505) :
    AuxNs1146 hh h_step_10505 dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := h_step_7063
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have aux_sym_9897 : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have aux_sym_1090 : AuxNs1146 (q₁ ≫ g') u h_step_10505 := hX.comp h_step_33835
  have M2 : AuxNs1146 (q₂ ≫ (aux_sym_2443 ≫ g)) u dA := hY.comp (aux_sym_5944.comp h_step_8017)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (aux_sym_2443 ≫ g) := by
    rw [h_step_50534, Category.assoc, h_step_49918]
  have h_step_23656 : AuxNs1146 ((q₁ ≫ g') ≫ hh) u dA := M2.of_scheme_lem_3 hcomp.symm
  have aux_sym_7414 : AuxNs1146 (q₁ ≫ g') u (dA.schemeComapDef_4 hh) := h_step_23656.of_scheme_lem_6
  have heqv : h_step_10505.AuxNs202 (dA.schemeComapDef_4 hh) := aux_sym_1090.aux_sym_188 aux_sym_7414 (AuxStruct71.of_scheme_lem_83 u)
  exact (of_scheme_lem_425 dA hh).of_scheme_lem_298 heqv.symm

private theorem comap_of_ring_hom_lem_3
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (AuxStruct302 : ℕ → AuxNs588.{u}) (aux_sym_10112 : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (AuxStruct302 j) aux_sym_10112)
    (h_step_16086 : ringHomDef_78.{u} P)
    (h_step_34915 : ringHomDef_18.{u}) (h_step_16318 : ringHomDef_117.{u}) (h_step_24401 : sheafRingHomComapDef.{u})
    (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (aux_sym_10493 : AlgebraicGeometry.Flat (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))))
    (h_step_2684 : AuxNs2242.AuxNs327 P A) (h_step_12183 : AuxNs2242.AuxNs327 P (A.aux_sym_125 L f))
    (h_step_24716 : ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).dim
      ≤ (A.aux_sym_125 L f).dim) :
    AuxNs1146
      (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
        (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
      (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
        ((AuxNs3509.sheafDef_10 A aux_sym_6589).comap
          (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
            (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L
              (ringHomDef_145 A aux_sym_6589 L f))))).auxDef_2183.toAuxStruct71
      (AuxNs3509.auxDef_5696 A aux_sym_6589 hinv (AuxNs2242.auxDef_658 AuxStruct302 A)).auxDef_203 := by
  have := aux_sym_10493
  have h_step_9551 : (AuxNs3509.auxDef_9862 A aux_sym_6589).AuxNs91 :=
    AuxNs1715.aux_lem_16126 h_step_14244 P A h_step_2684
  have h_step_21685 : ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).AuxNs91 :=
    h_step_34915 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_9551
  have hadm := h_step_24401 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_9551 h_step_21685
    (AuxNs3509.sheafDef_10 A aux_sym_6589)
    (AuxNs1715.aux_lem_25670 h_step_14244 P A h_step_2684)
    (AuxNs1715.aux_lem_11991 h_step_14244 P A h_step_2684)
  have h_step_27837 : ∀ x : ↥((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).scheme,
      aux_sym_9990 ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).ideal x
        ≤ ((((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L
            (ringHomDef_145 A aux_sym_6589 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_16318 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_9551 x]
    exact AuxNs1715.aux_le_lem_4753 h_step_14244 P A h_step_2684 _
  exact SchemeSheafNs26.comap_of_sheaf_ring_hom_lem_5 hderiv h_step_14244 hinv P hmono AuxStruct302 aux_sym_10112 hspec
    A (A.aux_sym_125 L f) h_step_2684.fld_1950 h_step_12183.fld_1950
    (AuxNs3509.auxDef_9862 A aux_sym_6589) h_step_9551
    (AuxNs1715.aux_le_lem_4753 h_step_14244 P A h_step_2684)
    (SchemeSheafNs24.aux_le_lem_6586 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_21685 h_step_27837 h_step_24716
    (AuxNs3509.sheafDef_10 A aux_sym_6589)
    (AuxNs1715.aux_lem_25670 h_step_14244 P A h_step_2684)
    (AuxNs1715.aux_lem_11991 h_step_14244 P A h_step_2684)
    hadm.1 hadm.2 h_step_16086

theorem of_ring_hom_lem_105
    (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u}) (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hderiv : schemeSheafRingHomDef.{u})
    (h_step_34915 : ringHomDef_18.{u}) (h_step_16318 : ringHomDef_117.{u}) (h_step_24401 : sheafRingHomComapDef.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (AuxStruct302 : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (AuxStruct302 j) B)
    (h_step_16086 : ringHomDef_78.{u} P)
    (h_step_43063 : AuxNs2242.auxDef_3422.{u} P)
    (A : AuxNs6492.{u}) (aux_sym_6589 : A.AuxNs91)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f))]
    (hv' : (A.aux_sym_125 L f).AuxNs91)
    (h_step_2684 : AuxNs2242.AuxNs327 P A)
    (h_step_12183 : AuxNs2242.AuxNs327 P (A.aux_sym_125 L f))
    (h_step_24716 :
      ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).dim
        ≤ (A.aux_sym_125 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)
        ≫ ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_535))
    (h_step_33706 : schemeDef_59 (schemeRingHomDef_18 A aux_sym_6589 L f hv') ≤ (A.aux_sym_125 L f).dim)
    (d : AuxStruct155 A.scheme) (d' : AuxStruct155 (A.aux_sym_125 L f).scheme)
    (hd : AuxNs1146 (AuxNs3509.auxDef_11962 A aux_sym_6589)
      (AuxNs3509.auxDef_5696 A aux_sym_6589 hinv (AuxNs2242.auxDef_658 AuxStruct302 A)).auxDef_203 d.auxDef_203)
    (hd' : AuxNs1146 (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
      (AuxNs3509.auxDef_5696 (A.aux_sym_125 L f) hv' hinv
        (AuxNs2242.auxDef_658 AuxStruct302 (A.aux_sym_125 L f))).auxDef_203 d'.auxDef_203) :
    AuxNs1146 (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) d'.auxDef_203 d.auxDef_203 := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f)) :=
    inferInstance
  have h_step_53598 : (AuxNs3509.auxDef_9862 A aux_sym_6589).AuxNs91 :=
    AuxNs1715.aux_lem_16126 h_step_14244 P A h_step_2684
  have h_step_1051 : (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').AuxNs91 :=
    AuxNs1715.aux_lem_16126 h_step_14244 P (A.aux_sym_125 L f) h_step_12183
  have h_step_44990 : ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).AuxNs91 :=
    h_step_34915 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_53598
  have h_step_34354 := of_ring_hom_lem_187 A aux_sym_6589 L f
  have hfg : AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 A aux_sym_6589) :=
    AuxNs3509.aux_lem_24739 A aux_sym_6589
  have hsg : AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 A aux_sym_6589) := (h_step_43063 A h_step_2684).1
  have h_step_10632 : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_11962 A aux_sym_6589) :=
    AuxNs3509.aux_lem_11847 A aux_sym_6589
  have hfg' : AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') :=
    AuxNs3509.aux_lem_24739 (A.aux_sym_125 L f) hv'
  have h_step_7063 : AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') :=
    (h_step_43063 (A.aux_sym_125 L f) h_step_12183).1
  have h_step_17600 : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') :=
    AuxNs3509.aux_lem_11847 (A.aux_sym_125 L f) hv'
  have h_step_29336 : AlgebraicGeometry.Flat (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))) :=
    of_scheme_lem_432 h_step_34354 hfA
  have hfp : AlgebraicGeometry.Flat (ringHomDef_144 A aux_sym_6589 L f) :=
    of_scheme_lem_432 h_step_34354.flip hfg
  have aux_sym_2720 : AlgebraicGeometry.Surjective (ringHomDef_144 A aux_sym_6589 L f) :=
    surjective_of_scheme_lem_7 h_step_34354.flip hsg
  have h_step_32857 : AlgebraicGeometry.Smooth (ringHomDef_144 A aux_sym_6589 L f) :=
    of_scheme_lem_360 h_step_34354.flip h_step_10632
  have h_step_34892 : CategoryTheory.IsPullback
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have h_step_7483 := of_scheme_lem_432 h_step_34892 hfp
  have h_step_51626 := surjective_of_scheme_lem_7 h_step_34892 aux_sym_2720
  have h_step_45552 := of_scheme_lem_360 h_step_34892 h_step_32857
  have h_step_10845 := of_scheme_lem_432 h_step_34892.flip hfg'
  have h_step_42676 := surjective_of_scheme_lem_7 h_step_34892.flip h_step_7063
  have h_step_40036 := of_scheme_lem_360 h_step_34892.flip h_step_17600
  have hT : AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      = AuxNs1396.schemeDef_183 ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
        (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f)) :=
    eq_of_ring_hom_lem_73 hderiv A aux_sym_6589 L f hv'
  have h_step_33204 : (AuxNs1396.schemeDef_183
      ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
        (ringHomDef_144 A aux_sym_6589 L f))).AuxNs91 :=
    @AuxNs6528.AuxNs1972.scheme_fld_9 aux_sym_7472
      ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)) h_step_44990
      (schemeRingHomDef_18 A aux_sym_6589 L f hv')
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)
        ≫ ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).aux_sym_535)
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      h_step_40036 hqc rfl
  have h_step_52550 : (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
        (ringHomDef_144 A aux_sym_6589 L f))).AuxNs91 := by
    rw [hT]
    exact h_step_33204
  have h_step_13759 : ((AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_5079
      [AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv']).AuxNs91 :=
    of_sheaf_lem_35 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
      h_step_1051 (AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv')
      (AuxNs1715.aux_lem_11991 h_step_14244 P (A.aux_sym_125 L f) h_step_12183)
  have h_step_33114 := @AuxNs6528.AuxNs1972.scheme_fld_9 aux_sym_7472
    ((AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_5079
      [AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv']) h_step_13759
    (schemeRingHomDef_18 A aux_sym_6589 L f hv')
    (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)
      ≫ (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_535)
    (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
    h_step_45552 h_step_52550.fld_16 rfl
  have h_step_17059 : AuxNs918
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).aux_sym_535
      [(AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))] := h_step_33114.aux_sym_2968
  have h_step_7777 : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).aux_sym_535 := h_step_52550.fld_2769
  have h_step_22315 : AuxNs4589
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).base
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).aux_sym_535
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).ideal
      (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))).mult
      ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
          (ringHomDef_144 A aux_sym_6589 L f))) :=
    @h_step_12497 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').base inferInstance h_step_1051.charZero
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').scheme
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').aux_sym_535 h_step_1051.smooth
      h_step_1051.fld_2769 (schemeRingHomDef_18 A aux_sym_6589 L f hv')
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      h_step_45552 h_step_52550.fld_2769
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').ideal
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv').mult h_step_1051.one_le_mult
      (AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv')
      (AuxNs1715.aux_lem_25670 h_step_14244 P (A.aux_sym_125 L f) h_step_12183)
  have h_step_35640 := AuxNs2242.of_sheaf_lem hT.symm
    h_step_33204.fld_2769 h_step_52550.fld_2769
    ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
    ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
    HEq.rfl h_step_22315
  have h_step_1640 := AuxNs2242.of_sheaf_list_lem_34 hT.symm
    [(AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))]
    [(AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))]
    HEq.rfl h_step_17059
  have h_step_4870 : ∀ x : ↥((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).scheme,
      aux_sym_9990 ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)).ideal x
        ≤ ((((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L
            (ringHomDef_145 A aux_sym_6589 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_16318 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_53598 x]
    exact AuxNs1715.aux_le_lem_4753 h_step_14244 P A h_step_2684 _
  have h_step_51534 := h_step_24401 (AuxNs3509.auxDef_9862 A aux_sym_6589) L (ringHomDef_145 A aux_sym_6589 L f) h_step_53598 h_step_44990
    (AuxNs3509.sheafDef_10 A aux_sym_6589)
    (AuxNs1715.aux_lem_25670 h_step_14244 P A h_step_2684)
    (AuxNs1715.aux_lem_11991 h_step_14244 P A h_step_2684)
  have hX : AuxNs1146
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
        ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))).auxDef_2183.toAuxStruct71
      (AuxNs3509.auxDef_5696 (A.aux_sym_125 L f) hv' hinv
        (AuxNs2242.auxDef_658 AuxStruct302 (A.aux_sym_125 L f))).auxDef_203 :=
    @SchemeSheafNs17.of_scheme_sheaf_lem_236 h_step_14244 aux_sym_7472 h_step_366 h_step_12497 hinv P hmono AuxStruct302 B hspec
      (A.aux_sym_125 L f) h_step_12183.fld_1950
      (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv') h_step_1051
      (AuxNs1715.aux_le_lem_4753 h_step_14244 P (A.aux_sym_125 L f) h_step_12183)
      (SchemeSheafNs24.aux_le_lem_6586 (A.aux_sym_125 L f) hv')
      (AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv')
      (AuxNs1715.aux_lem_25670 h_step_14244 P (A.aux_sym_125 L f) h_step_12183)
      (AuxNs1715.aux_lem_11991 h_step_14244 P (A.aux_sym_125 L f) h_step_12183)
      (schemeRingHomDef_18 A aux_sym_6589 L f hv')
      (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      h_step_45552 h_step_7483 h_step_51626 h_step_52550 h_step_33706
      ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
      h_step_22315 h_step_17059
  have h_step_33655 : AuxNs1146
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        (AuxNs1396.schemeDef_183 ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
          (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
        ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
        ((AuxNs3509.sheafDef_10 A aux_sym_6589).comap
          (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
            (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L
              (ringHomDef_145 A aux_sym_6589 L f))))).auxDef_2183.toAuxStruct71 :=
    @SchemeSheafNs17.of_scheme_sheaf_lem_236 h_step_14244 aux_sym_7472 h_step_366 h_step_12497 hinv P hmono AuxStruct302 B hspec
      (A.aux_sym_125 L f) h_step_12183.fld_1950
      ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f)) h_step_44990 h_step_4870 h_step_24716
      ((AuxNs3509.sheafDef_10 A aux_sym_6589).comap
        (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f))))
      h_step_51534.1 h_step_51534.2
      (schemeRingHomDef_18 A aux_sym_6589 L f hv')
      (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
      h_step_40036 h_step_10845 h_step_42676 h_step_33204 h_step_33706
      ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
      h_step_35640 h_step_1640
  have h_step_11557 : (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        (AuxNs1396.schemeDef_183 ((AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_125 L (ringHomDef_145 A aux_sym_6589 L f))
          (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
        ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))).auxDef_2183.toAuxStruct71
      = (AuxNs2495.sheafDef_7 hinv (A.aux_sym_125 L f) (fun S' _ i => AuxStruct302 i S')
        (AuxNs1396.schemeDef_183 (AuxNs3509.auxDef_9862 (A.aux_sym_125 L f) hv')
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))
        ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
          (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
            (ringHomDef_144 A aux_sym_6589 L f)))).auxDef_2183.toAuxStruct71 :=
    eq_of_heq (AuxNs2242.of_sheaf_lem_42 hinv (A.aux_sym_125 L f)
      (fun S' _ i => AuxStruct302 i S') hT.symm
      ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
      ((AuxNs3509.sheafDef_10 (A.aux_sym_125 L f) hv').comap
        (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f)))
      HEq.rfl)
  have hY := h_step_33655.of_scheme_lem_357 h_step_11557
  have aux_sym_5944 := comap_of_ring_hom_lem_3 hderiv h_step_14244 hinv P hmono AuxStruct302 B hspec h_step_16086
    h_step_34915 h_step_16318 h_step_24401 A aux_sym_6589 L f h_step_29336 h_step_2684 h_step_12183 h_step_24716
  exact of_scheme_lem_400 (pullback.fst A.aux_sym_535 (schemeRingHomDef_25 A.base L f))
    (AuxNs3509.auxDef_11962 A aux_sym_6589) (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv')
    (ringHomDef_144 A aux_sym_6589 L f)
    (pullback.fst (AuxNs3509.auxDef_9862 A aux_sym_6589).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.auxDef_9862 A aux_sym_6589).base L (ringHomDef_145 A aux_sym_6589 L f)))
    (pullback.fst (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
    (pullback.snd (AuxNs3509.auxDef_11962 (A.aux_sym_125 L f) hv') (ringHomDef_144 A aux_sym_6589 L f))
    hfA h_step_7483 hfg' h_step_51626 h_step_7063 pullback.condition h_step_34354.w.symm
    _ _ _ _ _ _ hX hY aux_sym_5944 hd hd'

private theorem of_scheme_lem_505
    (hinv : SchemeSheafListStruct6.{u}) (AuxStruct302 : ℕ → AuxNs588.{u})
    {T₁ T₂ : AuxNs6492.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.AuxNs91) (hv₂ : T₂.AuxNs91) (d : AuxStruct155 T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : AuxStruct71 Z)
    (aux_sym_9539 : ∀ e : AuxStruct155 T₂.scheme,
      AuxNs1146 (AuxNs3509.auxDef_11962 T₂ hv₂)
          (AuxNs3509.auxDef_5696 T₂ hv₂ hinv
            (AuxNs2242.auxDef_658 AuxStruct302 T₂)).auxDef_203 e.auxDef_203 →
        AuxNs1146 ψ' e.auxDef_203 w)
    (hd : AuxNs1146 (AuxNs3509.auxDef_11962 T₁ hv₁)
      (AuxNs3509.auxDef_5696 T₁ hv₁ hinv
        (AuxNs2242.auxDef_658 AuxStruct302 T₁)).auxDef_203 d.auxDef_203) :
    AuxNs1146 ψ d.auxDef_203 w := by
  subst hT
  have h_step_5535 : ψ = ψ' := eq_of_heq hψ
  subst h_step_5535
  exact aux_sym_9539 d hd

theorem of_sheaf_ring_hom_lem_8
    (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u}) (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hderiv : schemeSheafRingHomDef.{u})
    (h_step_34915 : ringHomDef_18.{u}) (h_step_16318 : ringHomDef_117.{u}) (h_step_24401 : sheafRingHomComapDef.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (AuxStruct302 : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (AuxStruct302 j) B)
    (h_step_16086 : ringHomDef_78.{u} P)
    (aux_sym_9274 : AuxNs2242.AuxNs2545 hinv P AuxStruct302)
    (h_step_23904 : AuxNs2242.auxDef_3012 hinv P AuxStruct302)
    (h_step_43063 : AuxNs2242.auxDef_3422.{u} P)
    (htv : AuxNs2242.auxDef_9576.{u})
    (htm : AuxNs2242.auxDef_10311.{u})
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))]
    (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E')
    (hV' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91)
    (hP' : P ((T.aux_sym_125 L f).aux_sym_5079 E').dim)
    (h_step_24716 :
      ((AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) (htv T hV)).aux_sym_125 L
          (ringHomDef_145 (AuxNs2495.aux_decl_30 T) (htv T hV) L (ringHomDef_85 T L f))).dim
        ≤ (T.aux_sym_125 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (AuxNs3509.auxDef_11962 ((AuxNs2495.aux_decl_30 T).aux_sym_125 L (ringHomDef_85 T L f))
            (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f) (htv T hV)))
          (ringHomDef_144 (AuxNs2495.aux_decl_30 T) (htv T hV) L (ringHomDef_85 T L f))
        ≫ ((AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) (htv T hV)).aux_sym_125 L
            (ringHomDef_145 (AuxNs2495.aux_decl_30 T) (htv T hV) L (ringHomDef_85 T L f))).aux_sym_535))
    (h_step_33706 : schemeDef_59
        (schemeRingHomDef_18 (AuxNs2495.aux_decl_30 T) (htv T hV) L (ringHomDef_85 T L f)
          (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f) (htv T hV)))
      ≤ (T.aux_sym_125 L f).dim) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 T).toAuxStruct71 := by
  have h_step_26621 : ∀ y : ↥(T.aux_sym_125 L f).scheme,
      aux_sym_9990 (T.aux_sym_125 L f).ideal y
        = aux_sym_9990 T.ideal ((pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) y) :=
    h_step_16318 T L f hV
  have h_step_53778 : ∀ x : ↥((T.aux_sym_125 L f).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_125 L f).aux_sym_5079 E').ideal x
        ≤ ((((T.aux_sym_125 L f).aux_sym_5079 E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (h_step_26621 x).le.trans (hO _)
  by_cases hemp : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (AuxNs2242.auxDef_12531 hinv AuxStruct302 T).length = 0 :=
      AuxNs2242.aux_eq_zero_lem_1807 hinv P AuxStruct302 T hV hP hO hemp
    have h_step_52126 : aux_sym_2398 ((T.aux_sym_125 L f).aux_sym_5079 E').ideal
        ((T.aux_sym_125 L f).aux_sym_5079 E').mult = ∅ :=
      eq_of_ring_hom_lem_36 T L f h_step_26621 hemp
    have h2 : (AuxNs2242.auxDef_12531 hinv AuxStruct302
        ((T.aux_sym_125 L f).aux_sym_5079 E')).length = 0 :=
      AuxNs2242.aux_eq_zero_lem_1807 hinv P AuxStruct302
        ((T.aux_sym_125 L f).aux_sym_5079 E') hV' hP' h_step_53778 h_step_52126
    exact AuxNs1146.of_scheme_lem_524
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 T).toAuxStruct71 h2 h1
  · have h_step_28024 : AuxNs2242.AuxNs327 P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have h_step_56197 : AuxNs2242.AuxNs327 P ((T.aux_sym_125 L f).aux_sym_5079 E') := by
      have h_step_46231 := surjective_of_ring_hom_lem T L f
      refine ⟨hP', h_step_53778, ?_, hV'⟩
      by_contra hcon
      exact hemp (eq_of_scheme_sheaf_lem_320
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, h_step_7688⟩ :=
      AuxNs2242.aux_eq_lem_9203 aux_sym_9274 h_step_23904 htv htm T h_step_28024
    obtain ⟨d', hd', h_step_31811⟩ :=
      AuxNs2242.aux_eq_lem_9203 aux_sym_9274 h_step_23904 htv htm
        ((T.aux_sym_125 L f).aux_sym_5079 E') h_step_56197
    rw [h_step_7688, h_step_31811]
    have hT : AuxNs2495.aux_decl_30 ((T.aux_sym_125 L f).aux_sym_5079 E')
        = (AuxNs2495.aux_decl_30 T).aux_sym_125 L (ringHomDef_85 T L f) :=
      eq_of_sheaf_ring_hom_lem T L f E' hE
    have aux_sym_10493 : AlgebraicGeometry.Flat
        (pullback.fst (AuxNs2495.aux_decl_30 T).aux_sym_535
          (schemeRingHomDef_25 (AuxNs2495.aux_decl_30 T).base L (ringHomDef_85 T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
    have h_step_21652 : AuxNs2242.AuxNs327 P
        ((AuxNs2495.aux_decl_30 T).aux_sym_125 L (ringHomDef_85 T L f)) := by
      rw [← hT]
      exact h_step_56197.aux_lem_9489 htv
    refine of_scheme_lem_505 hinv AuxStruct302 hT ((h_step_56197.aux_lem_9489 htv).valid)
      (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f) (htv T hV)) d'
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) HEq.rfl d.auxDef_203 ?_ hd'
    intro e he
    exact of_ring_hom_lem_105 h_step_14244 aux_sym_7472 h_step_366 h_step_12497 hderiv h_step_34915 h_step_16318 h_step_24401 hinv P
      hmono AuxStruct302 B hspec h_step_16086 h_step_43063 (AuxNs2495.aux_decl_30 T) (htv T hV) L (ringHomDef_85 T L f)
      (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f) (htv T hV))
      (h_step_28024.aux_lem_9489 htv) h_step_21652 h_step_24716 hqc h_step_33706 d e hd he

theorem of_sheaf_ring_hom_lem_5
    (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u}) (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hderiv : schemeSheafRingHomDef.{u})
    (h_step_34915 : ringHomDef_18.{u}) (h_step_16318 : ringHomDef_117.{u}) (h_step_24401 : sheafRingHomComapDef.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (AuxStruct302 : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (AuxStruct302 j) B)
    (h_step_16086 : ringHomDef_78.{u} P)
    (aux_sym_9274 : AuxNs2242.AuxNs2545 hinv P AuxStruct302)
    (aux_sym_7270 : AuxNs2242.SchemeSheafRingHomStruct4 hinv P AuxStruct302 B)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))]
    (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E')
    (hV' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91)
    (hP' : P ((T.aux_sym_125 L f).aux_sym_5079 E').dim)
    (h_step_24716 :
      ((AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T)
            (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV)).aux_sym_125 L
          (ringHomDef_145 (AuxNs2495.aux_decl_30 T)
            (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV) L (ringHomDef_85 T L f))).dim
        ≤ (T.aux_sym_125 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (AuxNs3509.auxDef_11962 ((AuxNs2495.aux_decl_30 T).aux_sym_125 L (ringHomDef_85 T L f))
            (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f)
              (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV)))
          (ringHomDef_144 (AuxNs2495.aux_decl_30 T)
            (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV) L (ringHomDef_85 T L f))
        ≫ ((AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T)
              (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV)).aux_sym_125 L
            (ringHomDef_145 (AuxNs2495.aux_decl_30 T)
              (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV) L
              (ringHomDef_85 T L f))).aux_sym_535))
    (h_step_33706 : schemeDef_59
        (schemeRingHomDef_18 (AuxNs2495.aux_decl_30 T)
          (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV) L (ringHomDef_85 T L f)
          (h_step_34915 (AuxNs2495.aux_decl_30 T) L (ringHomDef_85 T L f)
            (AuxNs2242.aux_lem_32915 aux_sym_7270 T hV)))
      ≤ (T.aux_sym_125 L f).dim) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv AuxStruct302 T).toAuxStruct71 := by
  exact of_sheaf_ring_hom_lem_8 h_step_14244 aux_sym_7472 h_step_366 h_step_12497 hderiv h_step_34915 h_step_16318 h_step_24401 hinv P hmono
    AuxStruct302 B hspec h_step_16086 aux_sym_9274 (AuxNs2242.aux_lem_21007 aux_sym_7270)
    (AuxNs2242.aux_lem_5545 aux_sym_7270)
    (AuxNs2242.aux_lem_32915 aux_sym_7270)
    (AuxNs2242.aux_lem_843 aux_sym_7270)
    T hV hP hO L f E' hE hV' hP' h_step_24716 hqc h_step_33706

end AuxNs6228

end AuxNs6572

end
