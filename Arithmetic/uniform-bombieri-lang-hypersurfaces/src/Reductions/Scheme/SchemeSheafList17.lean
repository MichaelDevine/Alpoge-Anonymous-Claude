import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs1715

def auxDef_10641 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    aux_sym_2398 (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def AuxNs3540 (S : AuxNs6492.{u}) (H : S.scheme.IdealSheafData)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  auxDef_10641 S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    AuxNs918 (s.proj 0 ≫ S.aux_sym_535) [AuxNs2495.sheafComapDef_15 s H 0]

theorem AuxNs3540.of_sheaf_lem_23 {S : AuxNs6492.{u}} {H : S.scheme.IdealSheafData}
    {s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary} {n : ℕ}
    (h : AuxNs3540 S H s n) : auxDef_10641 S s n := h.1

theorem AuxNs3540.aux_sym_3232 {S : AuxNs6492.{u}} {H : S.scheme.IdealSheafData}
    {s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary} {n : ℕ}
    (h : AuxNs3540 S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem AuxNs3540.of_sheaf_lem_29 {S : AuxNs6492.{u}}
    {H : S.scheme.IdealSheafData}
    {s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary} {n : ℕ}
    (h : AuxNs3540 S H s n) :
    AuxNs918 (s.proj 0 ≫ S.aux_sym_535) [AuxNs2495.sheafComapDef_15 s H 0] := h.2.2

private theorem ne_of_scheme_sheaf_lem_8 {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ aux_sym_9990 (⊤ : X.IdealSheafData) x :=
    (iff_of_sheaf_lem_11 (⊤ : X.IdealSheafData) x).2 hx
  rw [sheaf_eq_zero_lem] at h1
  exact absurd h1 (by simp)

private theorem comap_ne_of_scheme_sheaf_lem {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (aux_sym_5952 : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact aux_sym_5952 ((AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.2 h3
  exact ne_of_scheme_sheaf_lem_8 ⟨e.inv.base y, h4⟩

private theorem comap_ne_of_scheme_sheaf_lem_2 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (aux_sym_5952 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_ne_of_scheme_sheaf_lem (eqToIso h) J aux_sym_5952

private theorem comap_ne_of_scheme_sheaf_lem_5 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (aux_sym_5952 : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  comap_ne_of_scheme_sheaf_lem e.symm J aux_sym_5952

private theorem eq_of_scheme_sheaf_lem_135 {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : aux_sym_2398 I' m ∩ (D'.support : Set ↥X) = ∅) :
    aux_sym_2398 I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem comap_eq_of_scheme_sheaf_lem_219 {X Y : Scheme.{u}} (hinv : SchemeSheafListStruct6.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : aux_sym_2398 I m ∩ (D.support : Set ↥Y) = ∅) :
    aux_sym_2398 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.aux_sym_2465 e I m] at hx1
  have h_step_24250 : x ∈ (D.comap e.hom).support := hx2
  have h_step_5980 : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 h_step_24250
  have hmem : e.hom.base x ∈ aux_sym_2398 I m ∩ (D.support : Set ↥Y) := ⟨hx1, h_step_5980⟩
  rw [h] at hmem
  exact hmem

private theorem comap_eq_of_scheme_sheaf_lem_80 {X Y : Scheme.{u}} (hinv : SchemeSheafListStruct6.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : aux_sym_2398 I m ∩ (D.support : Set ↥Y) = ∅) :
    aux_sym_2398 (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  comap_eq_of_scheme_sheaf_lem_219 hinv (eqToIso h) I D m hsep

private theorem eq_of_scheme_sheaf_lem_186 {X Y : Scheme.{u}} (hinv : SchemeSheafListStruct6.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : aux_sym_2398 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    aux_sym_2398 I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have aux_sym_5336 : e.inv.base y ∈ aux_sym_2398 (I.comap e.hom) m := by
    rw [hinv.aux_sym_2465 e I m]
    show e.hom.base (e.inv.base y) ∈ aux_sym_2398 I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have aux_sym_5555 : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have h_step_32435 : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.2 h_step_32435
  have hmem : e.inv.base y ∈
      aux_sym_2398 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨aux_sym_5336, aux_sym_5555⟩
  rw [h] at hmem
  exact hmem

private theorem eq_of_list_lem_63 {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem list_lt_lem_16 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem list_lt_lem_8 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem eq_of_scheme_sheaf_lem_336 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : AuxNs3839 p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.aux_sym_166 i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.aux_sym_166 i) ++ u.aux_sym_5934 ([] : List X.IdealSheafData) i := by
    rw [← AuxNs3839.aux_eq_lem_5159 u i hi]
    exact AuxStruct155.sheaf_list_eq_of_scheme_lem_12 u.toAuxStruct155 E i
  have h2 : n < (E.map (u.aux_sym_166 i) ++ u.aux_sym_5934 ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [eq_of_list_lem_63 h1 n hn' h2]
  exact list_lt_lem_8 (u.aux_sym_166 i) E
    (u.aux_sym_5934 ([] : List X.IdealSheafData) i) n hn h2

private theorem subset_of_scheme_sheaf_lem_31 (h_step_14244 : AuxNs2545.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u}) (r : ℕ) (hr : r < (s.auxDef_279 t hinv).length) :
    aux_sym_2398 ((s.auxDef_279 t hinv).ideal (r + 1)) m ⊆
      ⇑((s.auxDef_279 t hinv).map r) ⁻¹' aux_sym_2398 ((s.auxDef_279 t hinv).ideal r) m := by
  have hlen := AuxNs3839.aux_lem_27339 s t hinv
  have h_step_33182 : r < (s.auxDef_13977 t).length := by
    rw [AuxNs3839.aux_eq_lem_5285]
    omega
  have hb : AuxNs5124 ((s.auxDef_279 t hinv).map r) ((s.auxDef_279 t hinv).center r) :=
    (s.auxDef_279 t hinv).fld_1324 r hr
  have heq : schemeSheafComapDef_21 ((s.auxDef_279 t hinv).map r) ((s.auxDef_279 t hinv).center r) ^ m *
      (s.auxDef_279 t hinv).ideal (r + 1)
        = ((s.auxDef_279 t hinv).ideal r).comap ((s.auxDef_279 t hinv).map r) :=
    AuxNs3839.comap_lem_43 s t hinv r h_step_33182
  have hsupp : (((s.auxDef_279 t hinv).center r).support : Set ↥((s.auxDef_279 t hinv).obj r)) ⊆
      aux_sym_2398 ((s.auxDef_279 t hinv).ideal r) m :=
    AuxNs3839.aux_subset_lem_63 s t hinv r h_step_33182
  exact h_step_14244.h_step_4648 ((s.auxDef_279 t hinv).map r) ((s.auxDef_279 t hinv).center r) hb
    ((s.auxDef_279 t hinv).ideal r) ((s.auxDef_279 t hinv).ideal (r + 1)) m heq hsupp

private theorem of_sheaf_comap_lem_5 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (S : AuxNs6492.{u}) (H : S.scheme.IdealSheafData) (hH : AuxNs918 S.aux_sym_535 [H])
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : AuxNs3839 (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (h_step_46701 : AuxNs3540 S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (aux_sym_5024 : ∀ r, r < t.length →
      K (r + 1) = schemeSheafDef_9 (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (h_step_43479 : ∀ r, r = t.length →
      aux_sym_2398 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (h_step_53513 : ∀ r, r < t.length → t.center r ≠ ⊤) :
    AuxNs3540 S H (s.auxDef_279 t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.aux_sym_166 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact AuxStruct155.subset_of_scheme_sheaf_lem_16 t.toAuxStruct155 hN
      ((s.boundary s.length)[j]'hbj) K h0 aux_sym_5024 r hr
  have h_step_32827 : ∀ r, r ≤ t.length →
      aux_sym_2398 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      aux_sym_2398 (t.ideal r) S.mult ∩
        ((t.aux_sym_166 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ aux_sym_2398 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have h_step_22439 : (s.auxDef_279 t hinv).length = s.length + t.length :=
    AuxNs3839.aux_lem_27339 s t hinv
  have hsle : s.length ≤ (s.auxDef_279 t hinv).length := by omega
  have hdesc : ∀ r, r < (s.auxDef_279 t hinv).length →
      aux_sym_2398 ((s.auxDef_279 t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.auxDef_279 t hinv).map r) ⁻¹' aux_sym_2398 ((s.auxDef_279 t hinv).ideal r) S.mult :=
    fun r hr => subset_of_scheme_sheaf_lem_31 h_step_14244 s t hinv r hr
  have h_step_20653 : ∀ r, r ≤ (s.auxDef_279 t hinv).length →
      ((s.auxDef_279 t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => AuxNs3839.aux_eq_lem_52 (s.auxDef_279 t hinv) r hr
  have h_step_19689 : (s.auxDef_13977 t).obj s.length = s.obj s.length :=
    AuxNs3839.aux_eq_lem_9702 s t (le_refl s.length)
  have h_step_26498 : (s.auxDef_279 t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom h_step_19689) := by
    rw [AuxNs3839.aux_eq_lem_15965 s t hinv s.length,
      AuxNs3839.comap_eq_lem_27 s t (le_refl s.length)]
  have h_step_40152 : (s.auxDef_279 t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom h_step_19689)) := by
    rw [AuxNs3839.aux_eq_lem_501 s t hinv s.length,
      AuxNs3839.comap_lem_21 s t (le_refl s.length)]
  have h_step_4646 : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.auxDef_279 t hinv).boundary s.length).length),
      aux_sym_2398 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        aux_sym_2398 ((s.auxDef_279 t hinv).ideal s.length) S.mult ∩
          ((((s.auxDef_279 t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.auxDef_279 t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have h_step_594 : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom h_step_19689))).length := by simpa using hiS
    have h_step_12520 : ((s.auxDef_279 t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom h_step_19689) :=
      (eq_of_list_lem_63 h_step_40152 i hiU h_step_594).trans
        (list_lt_lem_16
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom h_step_19689))
          (s.boundary s.length) i hiS h_step_594)
    exact eq_of_scheme_sheaf_lem_135 h_step_26498 h_step_12520
      (comap_eq_of_scheme_sheaf_lem_80 hinv h_step_19689 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (h_step_18426 : j < ((s.auxDef_279 t hinv).boundary (s.length + t.length)).length),
      aux_sym_2398 ((s.auxDef_279 t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.auxDef_279 t hinv).boundary (s.length + t.length))[j]'h_step_18426).support :
          Set ↥((s.auxDef_279 t hinv).obj (s.length + t.length))) = ∅ := by
    intro h_step_18426
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.aux_sym_3230
      have h_step_33444 : aux_sym_2398 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine eq_of_scheme_sheaf_lem_186 hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := h_step_32827 0 (Nat.zero_le _) (h_step_43479 0 hz.symm)
        rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_41] at h1
        exact eq_of_scheme_sheaf_lem_135 hI0.symm rfl h1
      have h_step_26841 : j < ((s.auxDef_279 t hinv).boundary s.length).length := by
        have h := h_step_20653 s.length hsle
        omega
      exact (s.auxDef_279 t hinv).aux_le_lem_7158 hdesc hj hsle
        (h_step_4646 j hbj h_step_26841 h_step_33444) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq h_step_22439.symm)
    · have h_step_19309 : (s.auxDef_13977 t).obj (s.length + t.length) = t.obj t.length :=
        AuxNs3839.aux_lem_12441 s t hpos
      have h_step_24852 : (s.auxDef_279 t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom h_step_19309) :=
        AuxNs3839.comap_lem_55 s t hinv hpos
      have h_step_41062 : (s.auxDef_279 t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom h_step_19309)) :=
        AuxNs3839.comap_lem_12 s t hinv hpos
      have h_step_44841 : j < (t.boundary t.length).length := by
        have h := AuxNs3839.aux_eq_lem_52 t t.length (le_refl t.length)
        omega
      have h_step_39635 : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom h_step_19309))).length := by simpa using h_step_44841
      have h_step_12886 : ((s.auxDef_279 t hinv).boundary (s.length + t.length))[j]'h_step_18426
          = ((t.boundary t.length)[j]'h_step_44841).comap (eqToHom h_step_19309) :=
        (eq_of_list_lem_63 h_step_41062 j h_step_18426 h_step_39635).trans
          (list_lt_lem_16
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom h_step_19309))
            (t.boundary t.length) j h_step_44841 h_step_39635)
      have h_step_50365 : (t.boundary t.length)[j]'h_step_44841
          = t.aux_sym_166 t.length ((s.boundary s.length)[j]'hbj) :=
        eq_of_scheme_sheaf_lem_336 t t.length (le_refl t.length) j hbj h_step_44841
      refine eq_of_scheme_sheaf_lem_135 h_step_24852 h_step_12886 ?_
      refine comap_eq_of_scheme_sheaf_lem_80 hinv h_step_19309 (t.ideal t.length)
        ((t.boundary t.length)[j]'h_step_44841) S.mult ?_
      exact eq_of_scheme_sheaf_lem_135 rfl h_step_50365
        (h_step_32827 t.length (le_refl t.length) (h_step_43479 t.length rfl))
  have htop : ∀ (h_step_18426 : j < ((s.auxDef_279 t hinv).boundary ((s.auxDef_279 t hinv).length)).length),
      aux_sym_2398 ((s.auxDef_279 t hinv).ideal ((s.auxDef_279 t hinv).length)) S.mult ∩
        ((((s.auxDef_279 t hinv).boundary ((s.auxDef_279 t hinv).length))[j]'h_step_18426).support :
          Set ↥((s.auxDef_279 t hinv).obj ((s.auxDef_279 t hinv).length))) = ∅ := by
    intro h_step_18426
    have h_step_21534 : j < ((s.auxDef_279 t hinv).boundary (s.length + t.length)).length := by
      have h := h_step_20653 (s.length + t.length) (le_of_eq h_step_22439.symm)
      omega
    exact (s.auxDef_279 t hinv).aux_le_lem_7158 hdesc hj (le_of_eq h_step_22439.symm)
      (hmid h_step_21534) ((s.auxDef_279 t hinv).length) (le_of_eq h_step_22439.symm) (le_refl _)
  refine ⟨?_, ?_, of_sheaf_lem_26 S (s.auxDef_279 t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have h_step_36107 : i < S.boundary.length := lt_trans hij hj
      have h_step_35736 : i < ((s.auxDef_279 t hinv).boundary s.length).length := by
        have h := h_step_20653 s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := AuxNs3839.aux_eq_lem_52 s s.length (le_refl s.length)
        omega
      have hbase : aux_sym_2398 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := h_step_46701.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.auxDef_279 t hinv).aux_le_lem_7158 hdesc h_step_36107 hsle
        (h_step_4646 i hiS h_step_35736 hbase) ((s.auxDef_279 t hinv).length) hsle (le_refl _)
    · have h_step_3684 : i = j := by omega
      subst h_step_3684
      exact htop hii
  · intro r hr
    rw [AuxNs3839.aux_eq_lem_3438]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [AuxNs3839.comap_lem_16 s t h]
      exact comap_ne_of_scheme_sheaf_lem_2 _ _ (h_step_46701.2.1 r h)
    · subst h
      rw [AuxNs3839.comap_lem_48 s t]
      have hpos : 0 < t.length := by omega
      exact comap_ne_of_scheme_sheaf_lem_2 _ _
        (comap_ne_of_scheme_sheaf_lem_5 t.isoZero (t.center 0) (h_step_53513 0 hpos))
    · rw [AuxNs3839.comap_lem_20 s t h]
      have hlt : r - s.length < t.length := by omega
      exact comap_ne_of_scheme_sheaf_lem_2 _ _ (h_step_53513 (r - s.length) hlt)

theorem of_sheaf_lem_39 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_30676 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : AuxNs918 S.aux_sym_535 [H])
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (h_step_46701 : AuxNs3540 S H s j) :
    AuxNs3540 S H
      (AuxNs2495.sheafDef_19 hinv T (AuxNs2242.auxDef_658 A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) :=
    aux_lem_32272 h_step_14244 S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := AuxNs3839.aux_eq_lem_52 s s.length (le_refl s.length)
    omega
  have h_step_9940 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535) (s.boundary s.length) := by
    have h := (h_step_14244.h_step_16567 S hV s.auxDef_2183 s.length (le_refl s.length)).aux_sym_2968
    simp at h
    with_unfolding_all exact h
  have h_step_42061 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using h_step_9940
  have hVc : (AuxNs3509.sheafListDef_2 S s hft [] 0).AuxNs91 :=
    of_sheaf_list_lem_4 h_step_14244 S hV s hft [] 0 h_step_42061
  have h_step_49794 : (AuxNs3509.sheafListDef_2 S s hft [] 0).dim ≤ T.dim := by
    have h1 := h_step_14244.h_step_36805 S hV s.auxDef_2183 s.length (le_refl s.length)
    have h2 : (AuxNs3509.sheafListDef_2 S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 h_step_30676
  have h_step_29835 : P (AuxNs3509.sheafListDef_2 S s hft [] 0).dim := hmono _ _ h_step_49794 h_step_44540
  have h_step_39400 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s hft [] 0 hVc
  have h_step_7549 := AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s hft [] 0 hVc
  have h_step_14296 : (AuxNs3509.sheafListDef_2 S s hft [] 0).boundary = s.boundary s.length := by
    rw [AuxNs3509.eq_of_sheaf_list_lem]
    simp
  have h_step_44033 : j < (AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.length := by
    rw [h_step_14296]
    exact hbj
  have h_step_19445 : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have h_step_10312 : ∀ D ∈ (s.boundary s.length).take 0,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨aux_sym_1068, h_step_12045, hcos⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A B j (hspec j)
    (AuxNs2242.auxDef_658 A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft h_step_49794 h_step_29835 hVc
    h_step_19445 h_step_10312
  obtain ⟨aux_sym_4569, bv, _, aux_sym_2752, _, aux_sym_8179, aux_sym_6041, h_step_17493, _⟩ :=
    (hspec j).shape (AuxNs3509.sheafListDef_2 S s hft [] 0) hVc h_step_29835 h_step_39400 h_step_7549 h_step_44033
  have h_step_29053 : ((AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.get ⟨j, h_step_44033⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact eq_of_list_lem_63 h_step_14296 j h_step_44033 hbj
  rw [h_step_12045]
  refine of_sheaf_comap_lem_5 h_step_14244 hinv S H hH s _ j hj hbj h_step_46701 ?_ aux_sym_4569 ?_ ?_ ?_ ?_
  · intro i hi
    exact of_sheaf_list_lem_37 h_step_14244 S hV s hft [] 0 hVc
      (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)) i hi
  · rw [aux_sym_2752, h_step_29053]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (aux_sym_8179 hb1).2.2
    · exact Or.inl (aux_sym_6041 r hr hb)
  · intro r h_step_12771
    have hrr' : r = (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).length := h_step_12771
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).length) (le_refl _)
    have h_step_7377 : x ∈ aux_sym_2398
        ((AuxStruct155.auxDef_8343 (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).toAuxStruct71).schemeSheafComapDef_4
          (s.ideal s.length) S.mult ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at h_step_7377
    have hmem : x ∈ aux_sym_2398
        (AuxNs4161.sheafDef_6 (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)))
        (AuxNs3509.sheafListDef_2 S s hft [] 0).mult ∩
        (((aux_sym_4569 ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).length)).support) :
          Set ↥((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).auxDef_136
            ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).length))) := ⟨h_step_7377, hx2⟩
    rw [h_step_17493] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (AuxNs3509.sheafListDef_2 S s hft [] 0) hVc h_step_29835 h_step_39400 h_step_7549
      h_step_44033 r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).1 htop)

abbrev auxDef_12949 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) (j : ℕ) :
    AuxNs3839 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_9862 T aux_sym_6589).mult
      (AuxNs3509.auxDef_9862 T aux_sym_6589).boundary :=
  AuxNs2495.auxDef_1477 hinv T (AuxNs2242.auxDef_658 A T)
    (AuxNs3509.auxDef_9862 T aux_sym_6589) j

abbrev auxDef_4966 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) :
    AuxNs3839 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_9862 T aux_sym_6589).mult
      (AuxNs3509.auxDef_9862 T aux_sym_6589).boundary :=
  auxDef_12949 T aux_sym_6589 hinv A (AuxNs3509.auxDef_9862 T aux_sym_6589).boundary.length

abbrev auxDef_13031 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((auxDef_4966 T aux_sym_6589 hinv A).proj (auxDef_4966 T aux_sym_6589 hinv A).length ≫
        (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535)) : AuxNs6492.{u} :=
  AuxNs3509.sheafListDef_2 (AuxNs3509.auxDef_9862 T aux_sym_6589) (auxDef_4966 T aux_sym_6589 hinv A) hft
    [AuxNs2495.sheafDef_29 (auxDef_4966 T aux_sym_6589 hinv A) (AuxNs3509.sheafDef_10 T aux_sym_6589)]
    (AuxNs3509.auxDef_9862 T aux_sym_6589).boundary.length

theorem aux_lem_10635 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (j : ℕ) (hj : j ≤ (AuxNs3509.auxDef_9862 T h.valid).boundary.length) :
    AuxNs3540 (AuxNs3509.auxDef_9862 T h.valid)
      (AuxNs3509.sheafDef_10 T h.valid) (auxDef_12949 T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : auxDef_12949 T h.valid hinv A 0
          = schemeSheafListDef_45 (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535
              (AuxNs3509.auxDef_9862 T h.valid).ideal
              (AuxNs3509.auxDef_9862 T h.valid).mult
              (AuxNs3509.auxDef_9862 T h.valid).boundary :=
        AuxNs3509.aux_lem_2755 hinv T (AuxNs2242.auxDef_658 A T)
          (AuxNs3509.auxDef_9862 T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact of_sheaf_lem_26 (AuxNs3509.auxDef_9862 T h.valid)
          (auxDef_12949 T h.valid hinv A 0) (AuxNs3509.sheafDef_10 T h.valid)
          (aux_lem_11991 h_step_14244 P T h)
  | succ n ih =>
      intro hj
      have hn : n < (AuxNs3509.auxDef_9862 T h.valid).boundary.length := hj
      have h_step_46701 := ih (Nat.le_of_succ_le hj)
      have hsucc : auxDef_12949 T h.valid hinv A (n + 1)
          = AuxNs2495.sheafDef_19 hinv T (AuxNs2242.auxDef_658 A T)
              (AuxNs3509.auxDef_9862 T h.valid) (auxDef_12949 T h.valid hinv A n) [] 0 n :=
        AuxNs3509.aux_lem_18004 hinv T (AuxNs2242.auxDef_658 A T)
          (AuxNs3509.auxDef_9862 T h.valid) n
      rw [hsucc]
      exact of_sheaf_lem_39 h_step_14244 hinv P hmono A B hspec T h.fld_1950
        (AuxNs3509.auxDef_9862 T h.valid) (aux_lem_16126 h_step_14244 P T h)
        (aux_le_lem_4753 h_step_14244 P T h) (h_step_14244.aux_le_lem_6586 T h.valid)
        (AuxNs3509.sheafDef_10 T h.valid) (aux_lem_11991 h_step_14244 P T h)
        (auxDef_12949 T h.valid hinv A n) n hn h_step_46701

private theorem list_lt_lem_3 {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i aux_sym_6739 hi => hQ (i + 1) (Nat.succ_lt_succ aux_sym_6739) (Nat.succ_lt_succ hi)) a ha''

theorem aux_le_lem_5160 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535),
      ∃ _hV : (auxDef_13031 T h.valid hinv A hft).AuxNs91,
        P (auxDef_13031 T h.valid hinv A hft).dim ∧
        ∃ aux_sym_1068 : (AuxStruct155.auxDef_8343
            (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).AuxNs5738
            ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
              (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
            ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
            (AuxNs3509.auxDef_9862 T h.valid).mult
            ((auxDef_4966 T h.valid hinv A).boundary
              (auxDef_4966 T h.valid hinv A).length),
          AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T) =
              (auxDef_4966 T h.valid hinv A).auxDef_279
                (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
                  (auxDef_4966 T h.valid hinv A)
                  hft
                  [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
                    (AuxNs3509.sheafDef_10 T h.valid)]
                  (AuxNs3509.auxDef_9862 T h.valid).boundary.length
                  (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) hinv ∧
            ∀ i ≤ (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71.length,
              aux_sym_2398
                  ((AuxStruct155.auxDef_8343
                      (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).schemeSheafComapDef_4
                    ((auxDef_4966 T h.valid hinv A).ideal
                      (auxDef_4966 T h.valid hinv A).length)
                    (AuxNs3509.auxDef_9862 T h.valid).mult i)
                  (AuxNs3509.auxDef_9862 T h.valid).mult =
                aux_sym_2398 ((A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i)
                  (auxDef_11915 (AuxNs3509.auxDef_9862 T h.valid).mult) := by
  have hV : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 := aux_lem_16126 h_step_14244 P T h
  have hO : ∀ x : ↥(AuxNs3509.auxDef_9862 T h.valid).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 T h.valid).ideal x ≤
        ((AuxNs3509.auxDef_9862 T h.valid).mult : ℕ∞) :=
    aux_le_lem_4753 h_step_14244 P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535) :=
    aux_lem_32272 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) hV
      (auxDef_4966 T h.valid hinv A) (auxDef_4966 T h.valid hinv A).length (le_refl _)
  have hadm := aux_lem_25670 h_step_14244 P T h
  have aux_sym_6647 := of_sheaf_lem_26 (AuxNs3509.auxDef_9862 T h.valid)
    (auxDef_4966 T h.valid hinv A) (AuxNs3509.sheafDef_10 T h.valid)
    (aux_lem_11991 h_step_14244 P T h)
  have h_step_52795 := of_sheaf_lem_16 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid)
    hV hO (AuxNs3509.sheafDef_10 T h.valid) hadm (auxDef_4966 T h.valid hinv A) aux_sym_6647
    (auxDef_4966 T h.valid hinv A).length (le_refl _)
  have h_step_787 : AuxNs918
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      ([AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)] ++
        ((auxDef_4966 T h.valid hinv A).boundary
          (auxDef_4966 T h.valid hinv A).length).drop
            (AuxNs3509.auxDef_9862 T h.valid).boundary.length) := by
    exact h_step_52795
  have hVc : (auxDef_13031 T h.valid hinv A hft).AuxNs91 :=
    of_sheaf_list_lem_4 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) hV
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length h_step_787
  have hdim : (auxDef_13031 T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := h_step_14244.h_step_36805 (AuxNs3509.auxDef_9862 T h.valid) hV
      (auxDef_4966 T h.valid hinv A).auxDef_2183 (auxDef_4966 T h.valid hinv A).length
      (le_refl _)
    have h2 := h_step_14244.aux_le_lem_6586 T h.valid
    have h3 : (auxDef_13031 T h.valid hinv A hft).dim ≤
        (AuxNs3509.auxDef_9862 T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (auxDef_13031 T h.valid hinv A hft).dim := hmono _ _ hdim h.fld_1950
  have hj : 0 < ([AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)] ++
      ((auxDef_4966 T h.valid hinv A).boundary
        (auxDef_4966 T h.valid hinv A).length).drop
          (AuxNs3509.auxDef_9862 T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have h_step_46701 := aux_lem_10635 h_step_14244 hinv P hmono A B hspec T h
    (AuxNs3509.auxDef_9862 T h.valid).boundary.length (le_refl _)
  have htop : auxDef_10641 (AuxNs3509.auxDef_9862 T h.valid) (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length := And.left h_step_46701
  have hsep : ∀ D ∈ ((auxDef_4966 T h.valid hinv A).boundary
        (auxDef_4966 T h.valid hinv A).length).take
          (AuxNs3509.auxDef_9862 T h.valid).boundary.length,
      aux_sym_2398 ((auxDef_4966 T h.valid hinv A).ideal
            (auxDef_4966 T h.valid hinv A).length)
          (AuxNs3509.auxDef_9862 T h.valid).mult ∩
        ((D.support : Set ↥((auxDef_4966 T h.valid hinv A).obj
          (auxDef_4966 T h.valid hinv A).length))) = ∅ :=
    list_lt_lem_3 _ _ _ htop
  obtain ⟨aux_sym_1068, heq, hcos⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A B 0 (hspec 0)
    (AuxNs2242.auxDef_658 A T) (fun _ _ _ => rfl)
    (AuxNs3509.auxDef_9862 T h.valid) hV hV.one_le_mult hO
    (auxDef_4966 T h.valid hinv A)
    [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.sheafDef_10 T h.valid)]
    (AuxNs3509.auxDef_9862 T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T) =
      AuxNs2495.sheafDef_19 hinv T (AuxNs2242.auxDef_658 A T)
        (AuxNs3509.auxDef_9862 T h.valid) (auxDef_4966 T h.valid hinv A)
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length 0 :=
    AuxNs3509.of_sheaf_lem_10 hinv T (AuxNs2242.auxDef_658 A T)
      (AuxNs3509.auxDef_9862 T h.valid) (AuxNs3509.sheafDef_10 T h.valid)
  refine ⟨hft, hVc, hP, aux_sym_1068, ?_, hcos⟩
  rw [hcover]
  exact heq

end AuxNs1715

end AuxNs6572

end
