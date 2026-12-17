import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_221 {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem comap_eq_of_scheme_sheaf_lem_172 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem mem_of_scheme_sheaf_lem_9 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem eq_of_scheme_sheaf_lem_177 {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem eq_of_scheme_lem_67 {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem eq_of_scheme_lem_7 {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact eq_of_scheme_lem_221 h.isoPullback _
  obtain ⟨z, hz⟩ := eq_of_scheme_lem_67 s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def schemeSheafComapDef_22 : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), AuxNs5124 π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, AuxNs5124 ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              schemeSheafComapDef_21 ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure AuxNs3172 (C : AuxStruct71 V) (B₁ B₂ : AuxStruct71 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₁.auxDef_136 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₂.auxDef_136 i))
    (a : ∀ i : ℕ, (C.auxDef_136 i).IdealSheafData) (i : ℕ) where
  iso : B₁.auxDef_136 i ≅ B₂.auxDef_136 i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure AuxNs3367 (f g : V ⟶ P) (C : AuxStruct71 V) (B₁ B₂ : AuxStruct71 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₁.auxDef_136 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₂.auxDef_136 i))
    (a : ∀ i : ℕ, (C.auxDef_136 i).IdealSheafData) : Prop where
  h_step_34302 :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  fld_1198 : ∀ i : ℕ, i < L → AuxNs5124 (B₁.aux_sym_1013 i) (B₁.center i)
  fld_1706 : ∀ i : ℕ, i < L → AuxNs5124 (B₂.aux_sym_1013 i) (B₂.center i)
  fld_1237 : ∀ i : ℕ, i < L → AuxNs5124 (C.aux_sym_1013 i) (C.center i)
  fld_2193 : ∀ i : ℕ, i < L →
    schemeSheafComapDef_21 (C.aux_sym_1013 i) (C.center i) * a (i + 1) = (a i).comap (C.aux_sym_1013 i)
  fld_2760 : ∀ i : ℕ, i < L → a i ≤ C.center i
  comap_fld_9 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  comap_fld_6 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  fld_1047 : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.aux_sym_535 i).base x ∈ Set.range f.base
  fld_642 : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.aux_sym_535 i).base x ∈ Set.range g.base
  aux_sym_7585 : schemeSheafComapDef_22.{u}
  sheaf_fld_3 : ∀ i : ℕ, i < L → ∀ J : (B₁.auxDef_136 i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  sheaf_fld_2 : ∀ i : ℕ, i < L → ∀ J : (B₂.auxDef_136 i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.aux_sym_1013 i) (B₁.aux_sym_1013 i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.aux_sym_1013 i) (B₂.aux_sym_1013 i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : AuxStruct71 V} {B₁ B₂ : AuxStruct71 P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₁.auxDef_136 i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.auxDef_136 i ⟶ B₂.auxDef_136 i)}
  {a : ∀ i : ℕ, (C.auxDef_136 i).IdealSheafData}

theorem AuxNs3367.aux_eq_lem_6667 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.auxDef_136 i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.auxDef_136 i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.aux_sym_535 i) (B₁.aux_sym_535 i) f :=
    le_of_scheme_lem_16 f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact eq_of_scheme_lem_7 hsq x (hd.fld_1047 i hi x hx)

theorem AuxNs3367.aux_eq_lem_10384 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.auxDef_136 i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.auxDef_136 i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.aux_sym_535 i) (B₂.aux_sym_535 i) g :=
    le_of_scheme_lem_16 g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact eq_of_scheme_lem_7 hsq x (hd.fld_642 i hi x hx)

theorem aux_le_lem_5975 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.h_step_34302
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def auxDef_3986 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a) :
    AuxNs3172 C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := aux_le_lem_5975 hd

theorem aux_eq_lem_16274 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a) :
    (auxDef_3986 hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem AuxNs3172.comap_eq_lem_31 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have h_step_2030 : ∀ y : ↥(C.auxDef_136 i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := mem_of_scheme_sheaf_lem_9 (hd.fld_2760 i hi) y hy
    obtain ⟨z, hz⟩ := eq_of_scheme_sheaf_lem_177 (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.aux_eq_lem_6667 i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.comap_fld_9 i hi, Scheme.IdealSheafData.comap_of_sheaf_lem_21, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.comap_fld_6 i hi, Scheme.IdealSheafData.comap_of_sheaf_lem_21] at this
      exact this
    rw [Scheme.IdealSheafData.comap_of_sheaf_lem_21]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact h_step_2030 y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.aux_eq_lem_10384 i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.comap_fld_6 i hi, Scheme.IdealSheafData.comap_of_sheaf_lem_21, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.comap_fld_9 i hi, Scheme.IdealSheafData.comap_of_sheaf_lem_21] at this
      exact this
    rw [Scheme.IdealSheafData.comap_of_sheaf_lem_21, ← hy, ← h_step_2030 y hyc]
    exact hy1
  have h_step_22516 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.sheaf_fld_3 i hi _ h1
  have h_step_22545 : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.sheaf_fld_2 i hi _ h2
  have h_step_38850 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom h_step_22545
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm h_step_22516 h_step_38850

theorem AuxNs3172.aux_eq_lem_14597 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.auxDef_136 (i + 1) ≅ B₂.auxDef_136 (i + 1),
      e.hom ≫ B₂.aux_sym_1013 i ≫ st.iso.inv = B₁.aux_sym_1013 i := by
  have h2 : AuxNs5124 (B₂.aux_sym_1013 i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.fld_1706 i hi).comap_of_scheme_sheaf_lem_47 st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, AuxNs3172.comap_eq_lem_31 hd hi st] at h2
  exact (hd.fld_1198 i hi).aux_lem_11617 h2

theorem AuxNs3172.aux_eq_lem_8582 {i : ℕ} (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.auxDef_136 (i + 1) ≅ B₂.auxDef_136 (i + 1))
    (he : e.hom ≫ B₂.aux_sym_1013 i ≫ st.iso.inv = B₁.aux_sym_1013 i) :
    e.hom ≫ B₂.aux_sym_1013 i = B₁.aux_sym_1013 i ≫ st.iso.hom := by
  rw [← he]
  simp

def AuxNs3172.auxDef_11139 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.auxDef_136 (i + 1) ≅ B₂.auxDef_136 (i + 1) :=
  (AuxNs3172.aux_eq_lem_14597 hd hi st).choose

theorem AuxNs3172.aux_eq_lem_10971 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    (AuxNs3172.auxDef_11139 hd hi st).hom ≫ B₂.aux_sym_1013 i ≫ st.iso.inv = B₁.aux_sym_1013 i :=
  (AuxNs3172.aux_eq_lem_14597 hd hi st).choose_spec

theorem AuxNs3172.aux_le_lem_580 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (AuxNs3172.auxDef_11139 hd hi st).inv := by
  intro hj
  have h_step_11018 : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.comap_fld_9 i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := AuxNs3172.comap_eq_lem_31 hd hi st
    rw [← h, comap_eq_of_scheme_sheaf_lem_172]
  have h_step_21566 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.comap_fld_6 i hi]
  have h_step_1431 : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← h_step_11018, h_step_21566]
  have hρ : AuxNs5124 (C.aux_sym_1013 i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← h_step_11018]
    exact hd.fld_1237 i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.aux_sym_1013 i = C.aux_sym_1013 i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := AuxNs3172.aux_eq_lem_10971 hd hi st
  have aux_sym_5848 : σ₂ (i + 1) hj ≫ B₂.aux_sym_1013 i = C.aux_sym_1013 i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (AuxNs3172.auxDef_11139 hd hi st).inv) ≫ B₁.aux_sym_1013 i
      = C.aux_sym_1013 i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (AuxNs3172.auxDef_11139 hd hi st).inv) ≫ B₁.aux_sym_1013 i
        = σ₂ (i + 1) hj ≫ (AuxNs3172.auxDef_11139 hd hi st).inv ≫ B₁.aux_sym_1013 i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.aux_sym_1013 i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.aux_sym_1013 i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.aux_sym_1013 i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [aux_sym_5848, Category.assoc]
  have hc : schemeSheafComapDef_21 (C.aux_sym_1013 i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.aux_sym_1013 i) := by
    rw [← h_step_11018]
    exact hd.fld_2193 i hi
  exact hd.aux_sym_7585 (B₁.auxDef_136 i) (B₁.auxDef_136 (i + 1)) (C.auxDef_136 i) (C.auxDef_136 (i + 1)) (B₁.aux_sym_1013 i)
    (B₁.center i) (hd.fld_1198 i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) h_step_1431
    (C.aux_sym_1013 i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (AuxNs3172.auxDef_11139 hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def AuxNs3172.aux_decl_289 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i) :
    AuxNs3172 C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := AuxNs3172.auxDef_11139 hd hi st
  compat := AuxNs3172.aux_le_lem_580 hd hi st

private def auxDef_8519 (hd : AuxNs3367 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → AuxNs3172 C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => auxDef_3986 hd
  | (i + 1), h =>
      AuxNs3172.aux_decl_289 hd (Nat.lt_of_succ_le h) (auxDef_8519 hd i (Nat.le_of_succ_le h))

theorem AuxStruct71.of_sheaf_comap_lem (B B' : AuxStruct71 P)
    {φ ψ : V ⟶ P} {D : AuxStruct71 V}
    (hlift : schemeSheafComapDef_22.{u})
    (h₁ : AuxNs1146 φ D B) (h₂ : AuxNs1146 ψ D B')
    (h_step_19431 : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.aux_sym_535 i).base x ∈ Set.range φ.base)
    (h_step_32417 : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.aux_sym_535 i).base x ∈ Set.range ψ.base)
    (h_step_45134 : ∀ i : ℕ, i < B.length → ∀ J : (B.auxDef_136 i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (h_step_15181 : ∀ i : ℕ, i < B'.length → ∀ J : (B'.auxDef_136 i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.auxDef_136 i).IdealSheafData)
    (aux_sym_6647 : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      schemeSheafComapDef_21 (D.aux_sym_1013 i) (D.center i) * b (i + 1) = (b i).comap (D.aux_sym_1013 i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.AuxNs202 B' := by
  unfold AuxNs1146 at h₁ h₂
  obtain ⟨h_step_1900, s₁, aux_sym_10234, h_step_6197, hc1⟩ := h₁
  obtain ⟨h_step_20847, s₂, hz2, h_step_29717, aux_sym_514⟩ := h₂
  have hd : AuxNs3367 φ ψ D B B' D.length s₁ s₂ b :=
    { h_step_34302 := aux_sym_6647
      fld_1198 := fun i hi => B.aux_lem_28122 i (by rw [← h_step_1900]; exact hi)
      fld_1706 := fun i hi => B'.aux_lem_28122 i (by rw [← h_step_20847]; exact hi)
      fld_1237 := fun i hi => D.aux_lem_28122 i hi
      fld_2193 := hsucc
      fld_2760 := hle
      comap_fld_9 := fun i hi => hc1 i hi
      comap_fld_6 := fun i hi => aux_sym_514 i hi
      fld_1047 := fun i hi => h_step_19431 i (by rw [← h_step_1900]; exact hi)
      fld_642 := fun i hi => h_step_32417 i (by rw [← h_step_20847]; exact hi)
      aux_sym_7585 := hlift
      sheaf_fld_3 := fun i hi => h_step_45134 i (by rw [← h_step_1900]; exact hi)
      sheaf_fld_2 := fun i hi => h_step_15181 i (by rw [← h_step_20847]; exact hi)
      pullback₁ := h_step_6197
      pullback₂ := h_step_29717
      zero₁ := aux_sym_10234
      zero₂ := hz2 }
  unfold AuxStruct71.AuxNs202
  refine ⟨h_step_1900.symm.trans h_step_20847,
    fun i hi => (auxDef_8519 hd i (le_of_le_of_eq hi h_step_1900.symm)).iso, ?_, ?_, ?_⟩
  · exact aux_eq_lem_16274 hd
  · intro i hi
    have aux_sym_5456 : i < D.length := by rw [h_step_1900]; exact hi
    exact AuxNs3172.aux_eq_lem_8582 (auxDef_8519 hd i aux_sym_5456.le)
      (AuxNs3172.auxDef_11139 hd aux_sym_5456 (auxDef_8519 hd i aux_sym_5456.le))
      (AuxNs3172.aux_eq_lem_10971 hd aux_sym_5456 (auxDef_8519 hd i aux_sym_5456.le))
  · intro i hi
    have aux_sym_5456 : i < D.length := by rw [h_step_1900]; exact hi
    exact AuxNs3172.comap_eq_lem_31 hd aux_sym_5456 (auxDef_8519 hd i aux_sym_5456.le)

end AuxNs6572

end
