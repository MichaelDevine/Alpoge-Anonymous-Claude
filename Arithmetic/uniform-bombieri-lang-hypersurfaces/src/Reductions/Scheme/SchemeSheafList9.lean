import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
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

theorem AuxNs1146.of_scheme_lem_3 {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X} (h : AuxNs1146 g t s) (hg : g = g') :
    AuxNs1146 g' t s := by
  subst hg
  exact h

theorem AuxNs1146.of_scheme_lem_357 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : AuxStruct71 X'} {s : AuxStruct71 X} (h : AuxNs1146 g t s) (ht : t = t') :
    AuxNs1146 g t' s := by
  subst ht
  exact h

theorem AuxNs1146.of_scheme_lem_36 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s s' : AuxStruct71 X} (h : AuxNs1146 g t s) (hs : s = s') :
    AuxNs1146 g t s' := by
  subst hs
  exact h

theorem AuxNs1146.of_scheme_lem_6 {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : AuxStruct71 Q} {s : AuxStruct71 X}
    (hu : AuxNs1146 (φ ≫ h) u s) :
    AuxNs1146 φ u (s.schemeComapDef_4 h) := by
  have ht : AuxNs1146 h (s.schemeComapDef_4 h) s :=
    of_scheme_lem_425 s h
  have hw : AuxNs1146 φ ((s.schemeComapDef_4 h).schemeComapDef_4 φ) (s.schemeComapDef_4 h) :=
    of_scheme_lem_425 (s.schemeComapDef_4 h) φ
  have hwc : AuxNs1146 (φ ≫ h) ((s.schemeComapDef_4 h).schemeComapDef_4 φ) s := hw.comp ht
  exact hw.of_scheme_lem_298 (hwc.aux_lem_392 hu)

theorem comap_iff_of_scheme_sheaf_lem_8 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h aux_sym_5952
    apply h
    rw [aux_sym_5952, htop]
  · intro aux_sym_5952 h
    apply aux_sym_5952
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace AuxNs2242

theorem of_sheaf_lem {T₁ T₂ : AuxNs6492.{u}} (hT : T₁ = T₂)
    (h_step_6465 : AlgebraicGeometry.LocallyOfFiniteType T₁.aux_sym_535)
    (h_step_12893 : AlgebraicGeometry.LocallyOfFiniteType T₂.aux_sym_535)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := h_step_12893;
      AuxNs4589 T₂.base T₂.aux_sym_535 T₂.ideal T₂.mult H₂) :
    haveI := h_step_6465;
      AuxNs4589 T₁.base T₁.aux_sym_535 T₁.ideal T₁.mult H₁ := by
  subst hT
  have h_step_29811 : H₁ = H₂ := eq_of_heq hH
  subst h_step_29811
  exact h

theorem of_sheaf_list_lem_34 {T₁ T₂ : AuxNs6492.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : AuxNs918 T₂.aux_sym_535 L₂) :
    AuxNs918 T₁.aux_sym_535 L₁ := by
  subst hT
  have h_step_36575 : L₁ = L₂ := eq_of_heq hL
  subst h_step_36575
  exact h

theorem comap_eq_of_scheme_lem_24 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    aux_sym_2398 (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases aux_sym_6589
    assumption
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    cases aux_sym_6589
    assumption
  rw [aux_sym_2465 T.base T.aux_sym_535 h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem le_of_sheaf_list_lem_5 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).dim ≤ S.dim :=
  h_step_14244.h_step_36805 S hV s.auxDef_2183 s.length le_rfl

private theorem of_sheaf_list_lem_16 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) (T₁ T₂ : AuxNs6492.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91) (hS : S.dim ≤ T₁.dim)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep h_step_28989 : ℕ) :
    AuxNs2495.sheafDef_19 hinv T₁ (auxDef_658 A T₁) S s extra keep h_step_28989 =
      AuxNs2495.sheafDef_19 hinv T₂ (auxDef_658 A T₂) S s extra keep h_step_28989 := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)
  · have h1 : (AuxNs3509.sheafListDef_2 S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (le_of_sheaf_list_lem_5 h_step_14244 S hV s hft extra keep) hS
    exact (AuxNs3509.of_sheaf_list_lem_56 hinv T₁ (auxDef_658 A T₁) S s extra keep h_step_28989
        hft h1).trans
      (AuxNs3509.of_sheaf_list_lem_56 hinv T₂ (auxDef_658 A T₂) S s extra keep h_step_28989
        hft (le_trans h1 hdim)).symm
  · exact (AuxNs3509.eq_of_sheaf_list_lem_23 hinv T₁ (auxDef_658 A T₁) S s extra
        keep h_step_28989 hft).trans
      (AuxNs3509.eq_of_sheaf_list_lem_23 hinv T₂ (auxDef_658 A T₂) S s extra
        keep h_step_28989 hft).symm

private theorem aux_lem_23130 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) (T₁ T₂ : AuxNs6492.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    AuxNs2495.auxDef_1477 hinv T₁ (auxDef_658 A T₁) S j =
      AuxNs2495.auxDef_1477 hinv T₂ (auxDef_658 A T₂) S j := by
  induction j with
  | zero =>
    rw [AuxNs3509.aux_lem_2755 hinv T₁ (auxDef_658 A T₁) S,
      AuxNs3509.aux_lem_2755 hinv T₂ (auxDef_658 A T₂) S]
  | succ n ih =>
    rw [AuxNs3509.aux_lem_18004 hinv T₁ (auxDef_658 A T₁) S n,
      AuxNs3509.aux_lem_18004 hinv T₂ (auxDef_658 A T₂) S n, ih]
    exact of_sheaf_list_lem_16 h_step_14244 hinv A T₁ T₂ hdim S hV hS
      (AuxNs2495.auxDef_1477 hinv T₂ (auxDef_658 A T₂) S n) [] 0 n

theorem of_sheaf_lem_2 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) (T₁ T₂ : AuxNs6492.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    AuxNs2495.sheafDef_7 hinv T₁ (auxDef_658 A T₁) S H =
      AuxNs2495.sheafDef_7 hinv T₂ (auxDef_658 A T₂) S H := by
  rw [AuxNs3509.of_sheaf_lem_10 hinv T₁ (auxDef_658 A T₁) S H,
    AuxNs3509.of_sheaf_lem_10 hinv T₂ (auxDef_658 A T₂) S H,
    aux_lem_23130 h_step_14244 hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact of_sheaf_list_lem_16 h_step_14244 hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem of_sheaf_lem_42 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → ℕ → S.AuxNs274)
    {S₁ S₂ : AuxNs6492.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (AuxNs2495.sheafDef_7 hinv T rc S₁ H₁).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T rc S₂ H₂).auxDef_2183.toAuxStruct71 := by
  subst hS
  have h_step_29811 : H₁ = H₂ := eq_of_heq hH
  subst h_step_29811
  exact HEq.refl _

def auxDef_3012 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) : Prop :=
  ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T) (d : AuxStruct155 T.scheme),
    AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_203 d.auxDef_203 →
      d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary

def auxDef_3422 (P : ℕ → Prop) : Prop :=
  ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
    AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 T h.valid) ∧
      AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 T h.valid)

def auxDef_9576 : Prop :=
  ∀ T : AuxNs6492.{u}, T.AuxNs91 → (AuxNs2495.aux_decl_30 T).AuxNs91

def auxDef_10311 : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ d : AuxStruct155 T.scheme,
    d.AuxNs5738 T.aux_sym_535 T.ideal T.mult (AuxNs2495.aux_decl_30 T).boundary →
      d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary

theorem aux_lem_21007 {hinv : SchemeSheafListStruct6.{u}} {P : ℕ → Prop}
    {A : ℕ → AuxNs588.{u}} {B : AuxNs588.{u}}
    (hd : SchemeSheafRingHomStruct4 hinv P A B) : auxDef_3012 hinv P A := by
  intro T h d hpb
  have hm : d.AuxNs5738 T.aux_sym_535 (AuxNs3509.auxDef_710 T h.valid)
      (AuxNs3509.auxDef_11811 T) T.boundary := hd.aux_sym_8225 T h d hpb
  exact ((aux_iff_lem_768 hinv P A B hd T h d).1).mpr hm

theorem aux_lem_5545 {hinv : SchemeSheafListStruct6.{u}} {P : ℕ → Prop}
    {A : ℕ → AuxNs588.{u}} {B : AuxNs588.{u}}
    (hd : SchemeSheafRingHomStruct4 hinv P A B) : auxDef_3422.{u} P := by
  intro T h
  exact ⟨hd.aux_sym_3461 T h, hd.fld_1475 T h⟩

theorem aux_lem_32915 {hinv : SchemeSheafListStruct6.{u}} {P : ℕ → Prop}
    {A : ℕ → AuxNs588.{u}} {B : AuxNs588.{u}}
    (hd : SchemeSheafRingHomStruct4 hinv P A B) : auxDef_9576.{u} := by
  intro T hT
  exact hd.fld_830 T hT

theorem aux_lem_843 {hinv : SchemeSheafListStruct6.{u}} {P : ℕ → Prop}
    {A : ℕ → AuxNs588.{u}} {B : AuxNs588.{u}}
    (hd : SchemeSheafRingHomStruct4 hinv P A B) : auxDef_10311.{u} := by
  intro T aux_sym_6589 d hm
  exact hd.fld_1784 T aux_sym_6589 d T.ideal T.mult hm

theorem AuxNs327.aux_lem_9489 {P : ℕ → Prop} {T : AuxNs6492.{u}} (h : AuxNs327 P T)
    (htv : auxDef_9576.{u}) : AuxNs327 P (AuxNs2495.aux_decl_30 T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.fld_1950
  · exact h.aux_sym_10154
  · exact h.fld_1585

theorem aux_eq_lem_9203 {hinv : SchemeSheafListStruct6.{u}} {P : ℕ → Prop}
    {A : ℕ → AuxNs588.{u}} (h_step_14244 : AuxNs2545 hinv P A)
    (hdesc : auxDef_3012 hinv P A) (htv : auxDef_9576.{u}) (htm : auxDef_10311.{u})
    (T : AuxNs6492.{u}) (h : AuxNs327 P T) :
    ∃ d : AuxStruct155 T.scheme,
      AuxNs1146
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid)
          (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid hinv
            (auxDef_658 A (AuxNs2495.aux_decl_30 T))).auxDef_203 d.auxDef_203 ∧
        (auxDef_12531 hinv A T).toAuxStruct71 = d.auxDef_203 := by
  obtain ⟨d0, aux_sym_6653⟩ := h_step_14244.aux_sym_9318 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv)
  obtain ⟨d, h_step_26266⟩ :=
    AuxNs3509.aux_eq_lem_8787
      (T := AuxNs2495.aux_decl_30 T)
      (S := AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid)
      (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid)
      (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid hinv
        (auxDef_658 A (AuxNs2495.aux_decl_30 T)))
      ⟨d0, aux_sym_6653⟩
  have hpb : AuxNs1146
      (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid)
      (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv).valid hinv
        (auxDef_658 A (AuxNs2495.aux_decl_30 T))).auxDef_203 d.auxDef_203 :=
    AuxNs3509.aux_lem_30164 _ _ h_step_26266
  have hm0 : d.AuxNs5738 (AuxNs2495.aux_decl_30 T).aux_sym_535 (AuxNs2495.aux_decl_30 T).ideal
      (AuxNs2495.aux_decl_30 T).mult (AuxNs2495.aux_decl_30 T).boundary :=
    hdesc (AuxNs2495.aux_decl_30 T) (h.aux_lem_9489 htv) d hpb
  have hm : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [aux_eq_lem_4175,
    AuxNs3509.aux_eq_lem_8337 hinv T (auxDef_658 A T) h.valid h.aux_ne_lem_120
      (h.aux_lem_9489 htv).valid d h_step_26266]
  exact AuxNs3509.aux_eq_lem_4936 T d hm

theorem of_scheme_lem_442 (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) {T₁ T₂ : AuxNs6492.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.AuxNs91) (hv₂ : T₂.AuxNs91) (d : AuxStruct155 T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : AuxStruct71 Z)
    (aux_sym_9539 : ∀ e : AuxStruct155 T₂.scheme,
      AuxNs1146 (AuxNs3509.auxDef_11962 T₂ hv₂)
          (AuxNs3509.auxDef_5696 T₂ hv₂ hinv (auxDef_658 A T₂)).auxDef_203 e.auxDef_203 →
        AuxNs1146 ψ e.auxDef_203 w)
    (hd : AuxNs1146 (AuxNs3509.auxDef_11962 T₁ hv₁)
      (AuxNs3509.auxDef_5696 T₁ hv₁ hinv (auxDef_658 A T₁)).auxDef_203 d.auxDef_203) :
    AuxNs1146 (eqToHom (congrArg AuxNs6492.scheme hT) ≫ ψ) d.auxDef_203 w := by
  cases hT
  have h : AuxNs1146 ψ d.auxDef_203 w := aux_sym_9539 d hd
  refine h.of_scheme_lem_3 ?_
  simp

end AuxNs2242

end AuxNs6572

end
