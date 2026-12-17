import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmoduleMem3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {W Y : Scheme.{u}}

private theorem of_scheme_lem_156 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem surjective_of_scheme_lem_9 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem aux_le_lem_10024 (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : AuxStruct71 W) (s : AuxStruct71 Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.auxDef_136 i ⟶ s.auxDef_136 i))
    (aux_sym_6647 : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.aux_sym_1013 i) (s.aux_sym_1013 i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have aux_sym_7449 : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk aux_sym_6647.symm)).flip
    exact ⟨of_scheme_lem_156 aux_sym_7449 inferInstance, surjective_of_scheme_lem_9 aux_sym_7449 inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨of_scheme_lem_156 (hsq n hn) hf, surjective_of_scheme_lem_9 (hsq n hn) hs⟩

structure AuxNs4276 (t₁ t₂ : AuxStruct71 W) (s₁ s₂ : AuxStruct71 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)) (i : ℕ) where
  iso : s₁.auxDef_136 i ≅ s₂.auxDef_136 i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure ComapStruct (g : W ⟶ Y) (t₁ t₂ : AuxStruct71 W) (s₁ s₂ : AuxStruct71 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)) : Prop where
  fld_1922 : ∀ i : ℕ, i < L → AuxNs5124 (s₁.aux_sym_1013 i) (s₁.center i)
  fld_1000 : ∀ i : ℕ, i < L → AuxNs5124 (s₂.aux_sym_1013 i) (s₂.center i)
  comap_fld : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  comap_fld_2 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  fld_2031 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  fld_395 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.aux_sym_1013 i) (s₁.aux_sym_1013 i) (γ₁ i hi.le)
  fld_2278 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.aux_sym_1013 i) (s₂.aux_sym_1013 i) (γ₂ i hi.le)
  fld_2156 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  fld_13 : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  fld_618 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  fld_2295 : ∀ i : ℕ, i < L → AuxNs5124 (t₁.aux_sym_1013 i) (t₁.center i)
  comap_fld_3 : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  fld_603 : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  fld_1857 : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.aux_sym_1013 i = t₁.aux_sym_1013 i ≫ (φ i hi.le).hom

theorem aux_le_lem_9962 {g : W ⟶ Y} {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    (hd : ComapStruct g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.fld_2156
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.fld_13
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.fld_603
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def auxDef_12962 {g : W ⟶ Y} {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    (hd : ComapStruct g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    AuxNs4276 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := aux_le_lem_9962 hd

theorem AuxNs4276.comap_eq_lem_31 {g : W ⟶ Y} {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    (hd : ComapStruct g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : AuxNs4276 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.fld_2031 i hi.le
  have := hd.fld_618 i hi.le
  refine SchemeSheafNs.eq_of_comap_lem_2 (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.comap_fld_2 i hi, hd.comap_fld_3 i hi]
  exact hd.comap_fld i hi

theorem AuxNs4276.aux_eq_lem_14597 {g : W ⟶ Y} {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    (hd : ComapStruct g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : AuxNs4276 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.auxDef_136 (i + 1) ≅ s₂.auxDef_136 (i + 1),
      e.hom ≫ s₂.aux_sym_1013 i ≫ st.iso.inv = s₁.aux_sym_1013 i := by
  have h2 := (hd.fld_1000 i hi).comap_of_scheme_sheaf_lem_47 st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [AuxNs4276.comap_eq_lem_31 hd hi st] at h2
  exact (hd.fld_1922 i hi).aux_lem_11617 h2

theorem AuxNs4276.aux_eq_lem_8582 {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    {i : ℕ} (st : AuxNs4276 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.auxDef_136 (i + 1) ≅ s₂.auxDef_136 (i + 1))
    (he : e.hom ≫ s₂.aux_sym_1013 i ≫ st.iso.inv = s₁.aux_sym_1013 i) :
    e.hom ≫ s₂.aux_sym_1013 i = s₁.aux_sym_1013 i ≫ st.iso.hom := by
  rw [← he]
  simp

private def schemeDef_267 {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem eq_of_scheme_lem_200 {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    schemeDef_267 x 0 hi = x := rfl

private def schemeDef_265 {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem eq_of_scheme_lem_175 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : schemeDef_265 N e x i hi = e i h := dif_pos h

private theorem eq_of_scheme_lem_115 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    schemeDef_265 N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem aux_le_lem_601 {g : W ⟶ Y} {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ⟶ s₁.auxDef_136 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.auxDef_136 i ⟶ s₂.auxDef_136 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.auxDef_136 i ≅ t₂.auxDef_136 i)}
    (hd : ComapStruct g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.auxDef_136 i ≅ s₂.auxDef_136 i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.aux_sym_1013 i = s₁.aux_sym_1013 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨schemeDef_267 (A := fun i : ℕ => s₁.auxDef_136 i) (B := fun i : ℕ => s₂.auxDef_136 i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [eq_of_scheme_lem_200]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [eq_of_scheme_lem_200]
      exact aux_le_lem_9962 hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have h_step_10567 : N < L := hN
    obtain ⟨e, h0, h_step_41723, hc⟩ := ih h_step_10567.le
    have h_step_41096 : γ₁ N h_step_10567.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N h_step_10567.le).hom ≫ γ₂ N h_step_10567.le := hc N (Nat.le_refl N)
    let st : AuxNs4276 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => h_step_41096 }
    obtain ⟨x, hx⟩ := AuxNs4276.aux_eq_lem_14597 hd h_step_10567 st
    have h_step_33044 : x.hom ≫ s₂.aux_sym_1013 N = s₁.aux_sym_1013 N ≫ (e N (Nat.le_refl N)).hom :=
      AuxNs4276.aux_eq_lem_8582 st x hx
    refine ⟨schemeDef_265 (A := fun i : ℕ => s₁.auxDef_136 i) (B := fun i : ℕ => s₂.auxDef_136 i) N e x,
      ?_, ?_, ?_⟩
    · rw [eq_of_scheme_lem_175 N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [eq_of_scheme_lem_175 N e x (Nat.succ_le_of_lt h), eq_of_scheme_lem_175 N e x h.le]
        exact h_step_41723 i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [eq_of_scheme_lem_115, eq_of_scheme_lem_175 _ _ _ (Nat.le_refl _)]
        exact h_step_33044
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have aux_sym_11024 : i ≤ N := Nat.lt_succ_iff.mp h
        rw [eq_of_scheme_lem_175 N e x aux_sym_11024]
        exact hc i aux_sym_11024
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [eq_of_scheme_lem_115]
        have ha : (γ₁ (N + 1) h_step_10567 ≫ x.hom) ≫ s₂.aux_sym_1013 N
            = t₁.aux_sym_1013 N ≫ (φ N h_step_10567.le).hom ≫ γ₂ N h_step_10567.le := by
          rw [Category.assoc, h_step_33044, ← Category.assoc, (hd.fld_395 N h_step_10567).w,
            Category.assoc, h_step_41096]
        have hb : ((φ (N + 1) h_step_10567).hom ≫ γ₂ (N + 1) h_step_10567) ≫ s₂.aux_sym_1013 N
            = t₁.aux_sym_1013 N ≫ (φ N h_step_10567.le).hom ≫ γ₂ N h_step_10567.le := by
          rw [Category.assoc, (hd.fld_2278 N h_step_10567).w, ← Category.assoc,
            hd.fld_1857 N h_step_10567, Category.assoc]
        have aux_sym_10560 : (s₂.center N).comap
            (t₁.aux_sym_1013 N ≫ (φ N h_step_10567.le).hom ≫ γ₂ N h_step_10567.le)
            = (t₁.center N).comap (t₁.aux_sym_1013 N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.comap_fld_2 N h_step_10567, hd.comap_fld_3 N h_step_10567]
        have h_step_47782 : AuxNs5008 ((s₂.center N).comap
            (t₁.aux_sym_1013 N ≫ (φ N h_step_10567.le).hom ≫ γ₂ N h_step_10567.le)) := by
          rw [aux_sym_10560]
          exact (hd.fld_2295 N h_step_10567).1
        exact (hd.fld_1000 N h_step_10567).aux_eq_lem_244 h_step_47782 ha hb

theorem AuxNs1146.aux_sym_188 {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : AuxStruct71 W} {s₁ s₂ : AuxStruct71 Y}
    (h₁ : AuxNs1146 g t₁ s₁) (h₂ : AuxNs1146 g t₂ s₂)
    (he : t₁.AuxNs202 t₂) : s₁.AuxNs202 s₂ := by
  obtain ⟨h_step_38347, σ₁, h_step_45118, h_step_6937, h_step_2859⟩ := h₁
  obtain ⟨h_step_14924, σ₂, h_step_34024, h_step_43185, h_step_50206⟩ := h₂
  obtain ⟨h_step_10611, φ, h_step_1004, h_step_23578, hφc⟩ := he
  have aux_sym_6822 := aux_le_lem_10024 g t₁ s₁ t₁.length σ₁ h_step_45118 h_step_6937
  have hd : ComapStruct g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi h_step_10611)) φ := by
    refine ⟨fun i hi => s₁.aux_lem_28122 i (by omega),
      fun i hi => s₂.aux_lem_28122 i (by omega),
      h_step_2859, fun i hi => h_step_50206 i (by omega),
      fun i hi => (aux_sym_6822 i hi).1, h_step_6937, fun i hi => h_step_43185 i (by omega),
      h_step_45118, h_step_34024, fun i hi => (aux_sym_6822 i hi).2,
      fun i hi => t₁.aux_lem_28122 i hi, hφc, h_step_1004, h_step_23578⟩
  obtain ⟨e, h0, h_step_41723, hc⟩ := aux_le_lem_601 hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact h_step_41723 i (by omega)
  · intro i hi
    have h_step_53039 : i < t₁.length := by omega
    exact AuxNs4276.comap_eq_lem_31 hd h_step_53039
      { iso := e i h_step_53039.le, compat := fun _ => hc i h_step_53039.le }

end AuxNs6572

end
