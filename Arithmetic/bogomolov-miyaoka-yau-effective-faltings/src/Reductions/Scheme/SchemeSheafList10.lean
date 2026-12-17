import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace AuxNs6572

namespace AuxStruct155

variable {X : Scheme.{u}}

def aux_decl_44 (d : AuxStruct155 X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.auxDef_203.aux_decl_44 h

theorem aux_eq_lem_16179 (d : AuxStruct155 X) {i i' : ℕ} (h : i ≤ i') :
    d.auxDef_203.aux_decl_44 h = d.aux_decl_44 h := rfl

theorem aux_eq_lem_271 (d : AuxStruct155 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.aux_decl_44 hjl ≫ d.aux_decl_44 hij = d.aux_decl_44 (hij.trans hjl) :=
  d.auxDef_203.aux_eq_lem_9867 hij hjl

theorem aux_eq_lem_3760 (d : AuxStruct155 X) (i : ℕ) : d.aux_decl_44 (le_refl i) = 𝟙 (d.obj i) := by
  exact d.auxDef_203.aux_eq_lem_14093 (le_refl i)

theorem aux_eq_lem_14322 (d : AuxStruct155 X) (i : ℕ) : d.aux_decl_44 (Nat.le_succ i) = d.map i := by
  have h1 : d.auxDef_203.aux_sym_1013 i = d.map i := d.aux_eq_lem_15066 i
  have h2 : d.auxDef_203.aux_sym_1013 i = d.auxDef_203.aux_decl_44 (Nat.le_succ i) :=
    d.auxDef_203.aux_eq_lem_9810 i
  exact h2.symm.trans h1

@[reassoc]
theorem aux_eq_lem_11599 (d : AuxStruct155 X) (n : ℕ) :
    d.aux_decl_44 (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.auxDef_203.aux_eq_lem_8889 n
  rw [AuxStruct155.aux_eq_lem_9420, AuxStruct155.aux_eq_lem_16179, AuxStruct155.aux_eq_lem_10791] at h
  exact h.symm

private theorem aux_eq_lem_15261 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) :
    (s.auxDef_279 t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (aux_eq_lem_461 s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem aux_eq_lem_1351 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (i : ℕ) : (s.auxDef_279 t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [aux_lem_5087 s t h, h2]

def auxDef_8847 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) :
    ∀ i : ℕ, (s.auxDef_279 t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (aux_eq_lem_15261 s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (aux_eq_lem_1351 s t i)

private theorem of_scheme_lem_276 {Y : Scheme.{u}} (d : AuxStruct155 Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem eq_of_scheme_lem_228 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem aux_lem_27573 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) :
    (s.auxDef_279 t).map s.length ≫ (auxDef_8847 s t 0).hom =
      (auxDef_8847 s t 1).hom ≫ t.map 0 := by
  rw [aux_lem_3199 s t]
  exact of_scheme_lem_276 t (aux_eq_lem_14243 s t)
    (aux_eq_lem_461 s t (le_refl s.length)).symm (aux_eq_lem_15261 s t)
    (aux_eq_lem_1351 s t 0)

private theorem aux_lem_4122 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) (k : ℕ) :
    (s.auxDef_279 t).map (s.length + (k + 1)) ≫ (auxDef_8847 s t (k + 1)).hom =
      (auxDef_8847 s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [aux_lem_32554 s t hgt]
  exact eq_of_scheme_lem_228 t hab (aux_eq_lem_13144 s t hgt) (aux_lem_5087 s t hgt)
    (aux_eq_lem_1351 s t k) (aux_eq_lem_1351 s t (k + 1))

@[reassoc]
theorem aux_lem_22865 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) (i : ℕ) :
    (s.auxDef_279 t).map (s.length + i) ≫ (auxDef_8847 s t i).hom =
      (auxDef_8847 s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact aux_lem_27573 s t
  | succ k => exact aux_lem_4122 s t k

@[reassoc]
theorem aux_lem_13694 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left h s.length) ≫ (auxDef_8847 s t i).hom =
      (auxDef_8847 s t i').hom ≫ t.aux_decl_44 h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [aux_eq_lem_3760, aux_eq_lem_3760, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.auxDef_279 t).aux_decl_44 (Nat.le_succ (s.length + n)) ≫
            (s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left hn s.length) =
          (s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.auxDef_279 t).aux_eq_lem_271 (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.auxDef_279 t).aux_decl_44 (Nat.le_succ (s.length + n)) =
          (s.auxDef_279 t).map (s.length + n) :=
        (s.auxDef_279 t).aux_eq_lem_14322 (s.length + n)
      have aux_sym_7858 : t.aux_decl_44 (Nat.le_succ n) ≫ t.aux_decl_44 hn = t.aux_decl_44 (Nat.le_succ_of_le hn) :=
        t.aux_eq_lem_271 hn (Nat.le_succ n)
      have aux_sym_755 : t.aux_decl_44 (Nat.le_succ n) = t.map n := t.aux_eq_lem_14322 n
      calc (s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (auxDef_8847 s t i).hom
          = ((s.auxDef_279 t).map (s.length + n) ≫
              (s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left hn s.length)) ≫
              (auxDef_8847 s t i).hom := by
            rw [← e2, e1]
        _ = (s.auxDef_279 t).map (s.length + n) ≫
              ((s.auxDef_279 t).aux_decl_44 (Nat.add_le_add_left hn s.length) ≫ (auxDef_8847 s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.auxDef_279 t).map (s.length + n) ≫ ((auxDef_8847 s t n).hom ≫ t.aux_decl_44 hn) := by
            rw [ih]
        _ = ((s.auxDef_279 t).map (s.length + n) ≫ (auxDef_8847 s t n).hom) ≫ t.aux_decl_44 hn :=
            (Category.assoc _ _ _).symm
        _ = ((auxDef_8847 s t (n + 1)).hom ≫ t.map n) ≫ t.aux_decl_44 hn := by
            rw [aux_lem_22865]
        _ = (auxDef_8847 s t (n + 1)).hom ≫ (t.map n ≫ t.aux_decl_44 hn) := Category.assoc _ _ _
        _ = (auxDef_8847 s t (n + 1)).hom ≫ t.aux_decl_44 (Nat.le_succ_of_le hn) := by
            rw [← aux_sym_755, aux_sym_7858]

end AuxStruct155

structure AuxNs4672 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct71 X')
    (s : AuxStruct71 X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.auxDef_136 j ⟶ s.auxDef_136 (idx j))
  fld_128 : idx s'.length = s.length
  fld_1214 : ∀ j : ℕ, j < s'.length → idx j < s.length
  fld_1596 : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.aux_sym_535 j) (s.aux_sym_535 (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.aux_sym_1013 j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.aux_decl_44 (le_of_lt (fld_1596 j hj))
  fld_176 : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  aux_sym_3232 : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.auxDef_136 i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.aux_sym_535 i).base z

namespace AuxNs4672

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def auxDef_109 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s) :
    s'.auxDef_136 s'.length ⟶ s.auxDef_136 s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.auxDef_136 c.fld_128)

private theorem of_scheme_lem_198 {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : AuxStruct71 A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.auxDef_136 n) (g : Y ⟶ B)
    (h : IsPullback f g (t.aux_sym_535 n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.auxDef_136 hn)) g (t.aux_sym_535 m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem aux_lem_13384 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) :
    IsPullback c.auxDef_109 (s'.aux_sym_535 s'.length) (s.aux_sym_535 s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.auxDef_136 c.fld_128))
      (s'.aux_sym_535 s'.length) (s.aux_sym_535 s.length) φ
  exact of_scheme_lem_198 c.fld_128 _ _ (c.isPullback s'.length le_rfl)

private theorem aux_le_lem_6536 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have aux_sym_5024 : c.idx n < c.idx (n + 1) := c.fld_1596 n hn'
      by_cases h_step_49023 : i < n
      · exact lt_trans (ih (le_of_lt hn') h_step_49023) aux_sym_5024
      · have h_step_15621 : i = n := by omega
        subst h_step_15621
        exact aux_sym_5024

private theorem eq_of_scheme_lem_329 {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem mem_of_scheme_sheaf_lem_17 {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def auxDef_10004 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.auxDef_136 i ≅ pullback φ (s.aux_sym_535 (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem aux_eq_lem_12798 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (auxDef_10004 c i hi).hom ≫ pullback.fst φ (s.aux_sym_535 (c.idx i)) = s'.aux_sym_535 i :=
  IsPullback.isoPullback_hom_fst _

private theorem aux_eq_lem_14393 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (auxDef_10004 c i hi).hom ≫ pullback.snd φ (s.aux_sym_535 (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem aux_lem_1567 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) : AuxNs3978 φ s' s := by
  refine ⟨c.idx, fun i hi => auxDef_10004 c i hi, c.fld_1214, aux_le_lem_6536 c, c.fld_128,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hx) _
        (eq_of_scheme_lem_329 φ (s.aux_sym_535 i) x)
    · rintro ⟨j, hj, rfl⟩
      refine mem_of_scheme_sheaf_lem_17 _ ?_
      intro htop
      refine c.aux_sym_3232 j hj ?_
      rw [c.fld_176 j hj, ← aux_eq_lem_14393 c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact aux_eq_lem_12798 c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, aux_eq_lem_12798, Category.assoc, AuxStruct71.eq_of_scheme_lem_138,
        aux_eq_lem_12798, AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_4611]
    · rw [Category.assoc, aux_eq_lem_14393, Category.assoc, AuxStruct71.of_scheme_lem_439,
        ← Category.assoc, aux_eq_lem_14393]
      exact c.step i hi
  · intro i hi
    rw [aux_eq_lem_14393]
    exact c.fld_176 i hi

theorem aux_lt_lem_329 {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695]
    exact hj
  have h2 := c.fld_1214 j h
  rwa [AuxStruct155.aux_eq_lem_6695] at h2

theorem aux_lt_lem_599 {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.fld_1596 j (by rw [AuxStruct155.aux_eq_lem_6695]; exact hj)

theorem aux_eq_lem_9322 {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) : c.idx d'.length = d.length := by
  simpa only [AuxStruct155.aux_eq_lem_6695] using c.fld_128

@[reassoc]
theorem aux_lem_20030 {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.aux_decl_44 (le_of_lt (c.aux_lt_lem_599 j hj)) := by
  have hj' : j < d'.auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695]
    exact hj
  have h := c.step j hj'
  rw [AuxStruct155.aux_eq_lem_15066] at h
  exact h

section h_step_20674

def auxDef_338 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem aux_eq_lem_2745 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) (h : j < s'.length) :
    auxDef_338 s t s' t' c e j = c.idx j := if_pos h

theorem aux_eq_lem_8333 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) (h : s'.length ≤ j) :
    auxDef_338 s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem aux_eq_lem_3183 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j) := by
  rw [aux_eq_lem_2745 s t s' t' c e j h]
  exact (AuxStruct155.aux_eq_lem_461 s t (le_of_lt (c.aux_lt_lem_329 j h))).symm

private theorem aux_eq_lem_14282 (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.auxDef_279 t').obj j = (s'.auxDef_279 t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem aux_lem_17442 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) (h : s'.length ≤ j) :
    (s.auxDef_279 t).obj (s.length + e.idx (j - s'.length)) =
      (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j) := by
  rw [aux_eq_lem_8333 s t s' t' c e j h]

private theorem aux_le_lem_6619 (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def auxDef_3323 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ) (h : j < s'.length) :
    (s'.auxDef_279 t').obj j ⟶ (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j) :=
  eqToHom (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (aux_eq_lem_3183 s t s' t' c e j h)

def auxDef_5935 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.auxDef_279 t').obj (s'.length + i) ⟶ (s.auxDef_279 t).obj (s.length + e.idx i) :=
  (AuxStruct155.auxDef_8847 s' t' i).hom ≫ e.map i hi ≫ (AuxStruct155.auxDef_8847 s t (e.idx i)).inv

def auxDef_8734 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.auxDef_279 t').obj j ⟶ (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j) :=
  if h : j < s'.length then auxDef_3323 s t s' t' c e j h
  else
    eqToHom (aux_eq_lem_14282 s' t' j (not_lt.1 h)) ≫
      auxDef_5935 s t s' t' c e (j - s'.length) (aux_le_lem_6619 s' t' j hj) ≫
      eqToHom (aux_lem_17442 s t s' t' c e j (not_lt.1 h))

private theorem aux_eq_lem_14545 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    auxDef_338 s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [aux_eq_lem_8333 s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.aux_eq_lem_9322]

private theorem aux_lt_lem_891 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    auxDef_338 s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [aux_eq_lem_2745 s t s' t' c e j h]
    have hc := c.aux_lt_lem_329 j h
    omega
  · have aux_sym_1561 : s'.length ≤ j := not_lt.1 h
    rw [aux_eq_lem_8333 s t s' t' c e j aux_sym_1561]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.aux_lt_lem_329 (j - s'.length) hlt
    omega

private theorem aux_lt_lem_790 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    auxDef_338 s t s' t' c e j < auxDef_338 s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [aux_eq_lem_2745 s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [aux_eq_lem_2745 s t s' t' c e (j + 1) h2]
      exact c.aux_lt_lem_599 j h
    · rw [aux_eq_lem_8333 s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.aux_lt_lem_329 j h
      omega
  · have aux_sym_1561 : s'.length ≤ j := by omega
    rw [aux_eq_lem_8333 s t s' t' c             e j aux_sym_1561,
      aux_eq_lem_8333 s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have aux_sym_5024 : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.aux_lt_lem_599 (j - s'.length)         hlt
    omega

private theorem of_scheme_lem_435 {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem of_scheme_lem_395 {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem of_scheme_lem_323 {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact of_scheme_lem_435 u (of_scheme_lem_395 v h)

private theorem eq_of_scheme_lem_85 {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem of_scheme_lem_52 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) :
    (a.auxDef_279 b).proj (a.length + 0) =
      (AuxStruct155.auxDef_8847 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := AuxStruct155.aux_eq_lem_1094 a b (le_refl a.length)
  have h2 : (AuxStruct155.auxDef_8847 a b 0).hom =
      eqToHom (AuxStruct155.aux_eq_lem_15261 a b) ≫ b.isoZero.inv := rfl
  show (a.auxDef_279 b).proj a.length =
      (AuxStruct155.auxDef_8847 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.aux_eq_lem_45]
  simp

private theorem of_scheme_lem_217 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) (n : ℕ) :
    (a.auxDef_279 b).proj (a.length + (n + 1)) =
      (AuxStruct155.auxDef_8847 a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := AuxStruct155.aux_lem_6845 a b hgt
  have h2 := AuxStruct155.aux_eq_lem_6754 b hsub
  have h3 : (AuxStruct155.auxDef_8847 a b (n + 1)).hom =
      eqToHom (AuxStruct155.aux_eq_lem_1351 a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem of_scheme_lem_394 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) (i : ℕ) :
    (a.auxDef_279 b).proj (a.length + i) =
      (AuxStruct155.auxDef_8847 a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact of_scheme_lem_52 a b
  | succ n => exact of_scheme_lem_217 a b n

private theorem eq_of_scheme_lem_483 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.auxDef_279 b).obj n) :
    (a.auxDef_279 b).auxDef_203.aux_sym_535 n = eqToHom hobj.symm ≫ a.auxDef_203.aux_sym_535 i := by
  subst hni
  have h1 := AuxStruct155.aux_eq_lem_1094 a b hi
  simp only [AuxStruct155.aux_eq_lem_9420, h1]
  rfl

private theorem of_scheme_lem_90 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.auxDef_279 b).obj n = (a.auxDef_279 b).obj (a.length + i)) :
    (a.auxDef_279 b).auxDef_203.aux_sym_535 n =
      (eqToHom hobj ≫ (AuxStruct155.auxDef_8847 a b i).hom) ≫
        b.auxDef_203.aux_sym_535 i ≫ a.auxDef_203.aux_sym_535 a.length := by
  subst hni
  simp only [AuxStruct155.aux_eq_lem_9420, of_scheme_lem_394 a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem aux_lem_12230 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (auxDef_8734 s t s' t' c e j hj) ((s'.auxDef_279 t').auxDef_203.aux_sym_535 j)
      ((s.auxDef_279 t).auxDef_203.aux_sym_535 (auxDef_338 s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have aux_sym_5060 : auxDef_8734 s t s' t' c e j hj = auxDef_3323 s t s' t' c e j h := dif_pos h
    have hidx : auxDef_338 s t s' t' c e j = c.idx j := aux_eq_lem_2745 s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j) :=
      aux_eq_lem_3183 s t s' t' c e j h
    refine of_scheme_lem_323 (eqToIso (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact aux_sym_5060
    · exact eq_of_scheme_lem_483 s' t' (show j = j from rfl) (le_of_lt h)
        (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)).symm
    · exact eq_of_scheme_lem_483 s t hidx (le_of_lt (c.aux_lt_lem_329 j h)) hobj
  · have aux_sym_1561 : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : auxDef_338 s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      aux_eq_lem_8333 s t s' t' c e j aux_sym_1561
    have aux_sym_5060 : auxDef_8734 s t s' t' c e j hj =
        eqToHom (aux_eq_lem_14282 s' t' j aux_sym_1561) ≫
          auxDef_5935 s t s' t' c e (j - s'.length) (aux_le_lem_6619 s' t' j hj) ≫
          eqToHom (aux_lem_17442 s t s' t' c e j aux_sym_1561) := dif_neg h
    refine of_scheme_lem_323
      (eqToIso (aux_eq_lem_14282 s' t' j aux_sym_1561) ≪≫
        AuxStruct155.auxDef_8847 s' t' (j - s'.length))
      ((AuxStruct155.auxDef_8847 s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (aux_lem_17442 s t s' t' c e j aux_sym_1561))
      ((e.isPullback (j - s'.length) (aux_le_lem_6619 s' t' j hj)).paste_vert
        c.aux_lem_13384) ?_ ?_ ?_
    · rw [aux_sym_5060]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact eq_of_scheme_lem_85 _ _ _ _ _
    · exact of_scheme_lem_90 s' t' hji (aux_eq_lem_14282 s' t' j aux_sym_1561)
    · exact of_scheme_lem_90 s t hidx (aux_lem_17442 s t s' t' c e j aux_sym_1561).symm

private theorem eq_of_scheme_lem_525 {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (aux_sym_2616 : C ⟶ D) (aux_sym_9157 : D ⟶ E) (aux_sym_3991 : E ⟶ F) :
    f1 ≫ f2 ≫ aux_sym_2616 ≫ aux_sym_9157 ≫ aux_sym_3991 = f1 ≫ (f2 ≫ aux_sym_2616) ≫ aux_sym_9157 ≫ aux_sym_3991 := by
  rw [Category.assoc]

private def auxDef_4782 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def auxDef_5255 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    {t' : AuxStruct155 (s'.obj s'.length)} {t : AuxStruct155 (s.obj s.length)}
    {c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203}
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem aux_lem_29717 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ auxDef_4782 c j (le_of_lt hj) =
      auxDef_4782 c (j + 1) hj ≫ s.aux_decl_44 (le_of_lt (c.aux_lt_lem_599 j hj)) :=
  c.aux_lem_20030 j hj

private theorem of_scheme_lem_289 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ auxDef_4782 c j (le_of_lt hj) ≫ g =
      auxDef_4782 c (j + 1) hj ≫ s.aux_decl_44 (le_of_lt (c.aux_lt_lem_599 j hj)) ≫ g := by
  rw [← Category.assoc, aux_lem_29717, Category.assoc]

private theorem aux_eq_lem_3657 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (aux_sym_10280 : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    auxDef_4782 c a ha = eqToHom aux_sym_10280 ≫ auxDef_4782 c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem aux_eq_lem_7648 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.auxDef_109 = auxDef_4782 c s'.length le_rfl ≫ eqToHom E := rfl

private theorem aux_lem_26107 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    {t' : AuxStruct155 (s'.obj s'.length)} {t : AuxStruct155 (s.obj s.length)}
    {c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203}
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ auxDef_5255 e i (le_of_lt hi) =
      auxDef_5255 e (i + 1) hi ≫ t.aux_decl_44 (le_of_lt (e.aux_lt_lem_599 i hi)) :=
  e.aux_lem_20030 i hi

private theorem of_scheme_lem_373 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    {t' : AuxStruct155 (s'.obj s'.length)} {t : AuxStruct155 (s.obj s.length)}
    {c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203}
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ auxDef_5255 e i (le_of_lt hi) ≫ g =
      auxDef_5255 e (i + 1) hi ≫ t.aux_decl_44 (le_of_lt (e.aux_lt_lem_599 i hi)) ≫ g := by
  rw [← Category.assoc, aux_lem_26107, Category.assoc]

private theorem aux_lem_28330 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    {t' : AuxStruct155 (s'.obj s'.length)} {t : AuxStruct155 (s.obj s.length)}
    {c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203}
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    auxDef_5255 e 0 (Nat.zero_le _) ≫ t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.auxDef_109 := by
  have e1 : t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.auxDef_203.aux_sym_535 (e.idx 0) :=
    (AuxStruct155.aux_eq_lem_11599 t (e.idx 0)).trans
      (AuxStruct155.aux_eq_lem_9420 t (e.idx 0)).symm
  have e2 : t'.auxDef_203.aux_sym_535 0 = t'.isoZero.hom :=
    (AuxStruct155.aux_eq_lem_9420 t' 0).trans (AuxStruct155.aux_eq_lem_45 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : auxDef_5255 e 0 (Nat.zero_le _) ≫ t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.auxDef_203.aux_sym_535 (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.auxDef_203.aux_sym_535 0 ≫ c.auxDef_109 = t'.isoZero.hom ≫ c.auxDef_109 :=
    congrArg (fun g => g ≫ c.auxDef_109) e2
  exact A.trans (hw.trans B)

private theorem of_scheme_lem_351 {s' : AuxStruct155 X'} {s : AuxStruct155 X}
    {t' : AuxStruct155 (s'.obj s'.length)} {t : AuxStruct155 (s.obj s.length)}
    {c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203}
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    auxDef_5255 e 0 (Nat.zero_le _) ≫ t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.auxDef_109 ≫ g := by
  have h := aux_lem_28330 e
  calc auxDef_5255 e 0 (Nat.zero_le _) ≫ t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (auxDef_5255 e 0 (Nat.zero_le _) ≫ t.aux_decl_44 (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.auxDef_109) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.auxDef_109 ≫ g := Category.assoc _ _ _

private theorem eq_of_scheme_lem_28 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (aux_sym_10280 : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.aux_decl_44 h = eqToHom aux_sym_10280 ≫ d.aux_decl_44 h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem of_scheme_lem_207 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.auxDef_279 t).aux_decl_44 hab =
      eqToHom (AuxStruct155.aux_eq_lem_461 s t hb) ≫ s.aux_decl_44 hab ≫
        eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [AuxStruct155.aux_eq_lem_3760, AuxStruct155.aux_eq_lem_3760]
      simp
  | succ m hm ih =>
      intro hb
      have h_step_52370 : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt h_step_52370
      rw [← AuxStruct155.aux_eq_lem_271 (s.auxDef_279 t) hm (Nat.le_succ m), AuxStruct155.aux_eq_lem_14322,
        AuxStruct155.aux_lem_2166 s t h_step_52370, ih hm', ← AuxStruct155.aux_eq_lem_271 s hm (Nat.le_succ m),
        ← AuxStruct155.aux_eq_lem_14322 s m]
      simp

private theorem of_scheme_lem_508 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (AuxStruct155.auxDef_8847 s t b).inv ≫ (s.auxDef_279 t).aux_decl_44 hd =
      t.aux_decl_44 h ≫ (AuxStruct155.auxDef_8847 s t a).inv := by
  have key := AuxStruct155.aux_lem_13694 s t h
  calc (AuxStruct155.auxDef_8847 s t b).inv ≫ (s.auxDef_279 t).aux_decl_44 hd
      = (AuxStruct155.auxDef_8847 s t b).inv ≫
          ((s.auxDef_279 t).aux_decl_44 hd ≫ (AuxStruct155.auxDef_8847 s t a).hom) ≫
            (AuxStruct155.auxDef_8847 s t a).inv := by simp
    _ = (AuxStruct155.auxDef_8847 s t b).inv ≫
          ((AuxStruct155.auxDef_8847 s t b).hom ≫ t.aux_decl_44 h) ≫
            (AuxStruct155.auxDef_8847 s t a).inv := by rw [key]
    _ = t.aux_decl_44 h ≫ (AuxStruct155.auxDef_8847 s t a).inv := by simp

private theorem of_scheme_lem_136 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.auxDef_279 t).obj (s.length + a) ⟶ W) :
    (AuxStruct155.auxDef_8847 s t b).inv ≫ (s.auxDef_279 t).aux_decl_44 hd ≫ g =
      t.aux_decl_44 h ≫ (AuxStruct155.auxDef_8847 s t a).inv ≫ g := by
  rw [← Category.assoc, of_scheme_lem_508 s t h hd, Category.assoc]

private theorem of_scheme_lem_194 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (AuxStruct155.auxDef_8847 s t i).inv ≫ (s.auxDef_279 t).aux_decl_44 h =
      t.aux_decl_44 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.aux_decl_44 hm ≫
        eqToHom (AuxStruct155.aux_eq_lem_461 s t hm).symm := by
  have h2 : (AuxStruct155.auxDef_8847 s t 0).inv =
      t.isoZero.hom ≫ eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_refl s.length)).symm := rfl
  have h1 : (AuxStruct155.auxDef_8847 s t i).inv ≫ (s.auxDef_279 t).aux_decl_44 (Nat.le_add_right s.length i) =
      t.aux_decl_44 (Nat.zero_le i) ≫ (AuxStruct155.auxDef_8847 s t 0).inv :=
    of_scheme_lem_508 s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.auxDef_279 t).aux_decl_44 hm =
      eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_refl s.length)) ≫ s.aux_decl_44 hm ≫
        eqToHom (AuxStruct155.aux_eq_lem_461 s t hm).symm :=
    of_scheme_lem_207 s t hm (le_refl s.length)
  calc (AuxStruct155.auxDef_8847 s t i).inv ≫ (s.auxDef_279 t).aux_decl_44 h
      = (AuxStruct155.auxDef_8847 s t i).inv ≫
          (s.auxDef_279 t).aux_decl_44 (Nat.le_add_right s.length i) ≫ (s.auxDef_279 t).aux_decl_44 hm := by
        rw [AuxStruct155.aux_eq_lem_271]
    _ = (t.aux_decl_44 (Nat.zero_le i) ≫ (AuxStruct155.auxDef_8847 s t 0).inv) ≫
          (s.auxDef_279 t).aux_decl_44 hm := by
        rw [← Category.assoc, h1]
    _ = t.aux_decl_44 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.aux_decl_44 hm ≫
          eqToHom (AuxStruct155.aux_eq_lem_461 s t hm).symm := by
        rw [h2, h3]
        simp

private theorem of_scheme_lem_188 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.auxDef_279 t).obj m ⟶ W) :
    (AuxStruct155.auxDef_8847 s t i).inv ≫ (s.auxDef_279 t).aux_decl_44 h ≫ g =
      t.aux_decl_44 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.aux_decl_44 hm ≫
        eqToHom (AuxStruct155.aux_eq_lem_461 s t hm).symm ≫ g := by
  rw [← Category.assoc, of_scheme_lem_194 s t hm h]
  simp

private theorem of_scheme_lem_327 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) :
    (AuxStruct155.auxDef_8847 s t 0).hom =
      eqToHom (AuxStruct155.aux_eq_lem_15261 s t) ≫ t.isoZero.inv := rfl

private def auxDef_7652 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.auxDef_279 t').obj (s'.length + i) ⟶ (s.auxDef_279 t).obj (s.length + e.idx i) :=
  (AuxStruct155.auxDef_8847 s' t' i).hom ≫ auxDef_5255 e i hi ≫
    (AuxStruct155.auxDef_8847 s t (e.idx i)).inv

private theorem aux_lem_11855 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) {j r q : ℕ} (hr : r = q)
    (h_step_48368 : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.auxDef_279 t').obj j = (s'.auxDef_279 t').obj (s'.length + r))
    (B : (s.auxDef_279 t).obj (s.length + e.idx r) = (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j))
    (aux_sym_10280 : (s'.auxDef_279 t').obj j = (s'.auxDef_279 t').obj (s'.length + q))
    (E2 : (s.auxDef_279 t).obj (s.length + e.idx q) =
      (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j)) :
    eqToHom A ≫ auxDef_7652 s t s' t' c e r h_step_48368 ≫ eqToHom B =
      eqToHom aux_sym_10280 ≫ auxDef_7652 s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem aux_eq_lem_2668 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.auxDef_279 t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j)) :
    auxDef_8734 s t s' t' c e j hj = eqToHom A ≫ auxDef_4782 c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem aux_lem_21937 (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (aux_sym_1561 : s'.length ≤ j) (h_step_33973 : j - s'.length = q)
    (hq : q ≤ t'.length)
    (aux_sym_10280 : (s'.auxDef_279 t').obj j = (s'.auxDef_279 t').obj (s'.length + q))
    (E2 : (s.auxDef_279 t).obj (s.length + e.idx q) =
      (s.auxDef_279 t).obj (auxDef_338 s t s' t' c e j)) :
    auxDef_8734 s t s' t' c e j hj =
      eqToHom aux_sym_10280 ≫ auxDef_7652 s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : auxDef_8734 s t s' t' c e j hj =
      eqToHom (aux_eq_lem_14282 s' t' j aux_sym_1561) ≫
        auxDef_7652 s t s' t' c e (j - s'.length) (aux_le_lem_6619 s' t' j hj) ≫
        eqToHom (aux_lem_17442 s t s' t' c e j aux_sym_1561) := dif_neg (not_lt.2 aux_sym_1561)
  exact h0.trans (aux_lem_11855 s t s' t' c e h_step_33973 (aux_le_lem_6619 s' t' j hj) hq
    (aux_eq_lem_14282 s' t' j aux_sym_1561) (aux_lem_17442 s t s' t' c e j aux_sym_1561) aux_sym_10280 E2)

private theorem aux_lem_22289 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : auxDef_338 s t s' t' c e j ≤ auxDef_338 s t s' t' c e (j + 1)) :
    (s'.auxDef_279 t').map j ≫ auxDef_8734 s t s' t' c e j (le_of_lt hj) =
      auxDef_8734 s t s' t' c e (j + 1) hj ≫ (s.auxDef_279 t).aux_decl_44 hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.aux_lt_lem_329 j hlt
      have hc1 : c.idx (j + 1) < s.length := c.aux_lt_lem_329 (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.aux_lt_lem_599 j hlt)
      rw [AuxStruct155.aux_lem_2166 s' t' hlt,
        aux_eq_lem_2668 s t s' t' c e j (le_of_lt hj) hlt
          (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt hlt))
          (aux_eq_lem_3183 s t s' t' c e j hlt),
        aux_eq_lem_2668 s t s' t' c e (j + 1) hj h1
          (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h1))
          (aux_eq_lem_3183 s t s' t' c e (j + 1) h1),
        eq_of_scheme_lem_28 (s.auxDef_279 t) (aux_eq_lem_2745 s t s' t' c e j hlt)
          (aux_eq_lem_2745 s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.auxDef_279 t).obj (aux_eq_lem_2745 s t s' t' c e (j + 1) h1))
          (congrArg (s.auxDef_279 t).obj (aux_eq_lem_2745 s t s' t' c e j hlt)).symm,
        of_scheme_lem_207 s t hmono (le_of_lt hc1)]
      simp [of_scheme_lem_289 c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.aux_lt_lem_329 j hlt
      have h_step_45027 : c.idx s'.length = s.length := c.aux_eq_lem_9322
      have h_step_55631 : c.idx (j + 1) = s.length := by rw [hjn]; exact h_step_45027
      have h_step_31396 : auxDef_338 s t s' t' c e j = c.idx j := aux_eq_lem_2745 s t s' t' c e j hlt
      have hidx1 : auxDef_338 s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [aux_eq_lem_8333 s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have h_step_27260 : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [AuxStruct155.aux_lem_2166 s' t' hlt,
        aux_eq_lem_2668 s t s' t' c               e j (le_of_lt hj) hlt
          (AuxStruct155.aux_eq_lem_461 s' t'          (le_of_lt hlt))
          (aux_eq_lem_3183 s t s' t' c e          j hlt),
        aux_lem_21937 s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.auxDef_279 t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.auxDef_279 t).obj hidx1.symm),
        eq_of_scheme_lem_28 (s.auxDef_279 t) h_step_31396 hidx1 hd h_step_27260
          (congrArg (s.auxDef_279 t).obj hidx1)
          (congrArg (s.auxDef_279 t).obj h_step_31396).symm]
      simp only [auxDef_7652, of_scheme_lem_327,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [of_scheme_lem_188                         s t (le_of_lt hcj) h_step_27260, of_scheme_lem_351 e,
        of_scheme_lem_289 c j hlt,
        aux_eq_lem_3657 c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        eq_of_scheme_lem_28 s (rfl : c.idx j = c.idx  j) h_step_55631
          (le_of_lt (c.aux_lt_lem_599 j          hlt)) (le_of_lt hcj)
          (congrArg s.obj h_step_55631) rfl,
        aux_eq_lem_7648 c (congrArg s.obj         h_step_45027)]
      simp
      all_goals exact eq_of_scheme_lem_525 _ _         _ _ _
  · have aux_sym_1561 : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have aux_sym_1386 : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.aux_lt_lem_599 q aux_sym_1386
    have h_step_39937 : auxDef_338 s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [aux_eq_lem_8333 s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have h_step_40972 : auxDef_338 s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [aux_eq_lem_8333 s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [aux_lem_21937 s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt aux_sym_1386) rfl
        (congrArg (s.auxDef_279 t).obj h_step_39937.symm),
      aux_lem_21937 s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) aux_sym_1386 rfl
        (congrArg (s.auxDef_279 t).obj h_step_40972.symm),
      eq_of_scheme_lem_28 (s.auxDef_279 t) h_step_39937 h_step_40972 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.auxDef_279 t).obj h_step_40972) (congrArg (s.auxDef_279 t).obj h_step_39937).symm]
    simp only [auxDef_7652, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [AuxStruct155.aux_lem_22865_assoc, of_scheme_lem_373 e q aux_sym_1386,
      of_scheme_lem_136 s t (le_of_lt hmono)]

private theorem aux_lem_16552 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.auxDef_279 t').auxDef_203.aux_sym_1013 j ≫ auxDef_8734 s t s' t' c e j (le_of_lt hj) =
      auxDef_8734 s t s' t' c e (j + 1) hj ≫
        (s.auxDef_279 t).auxDef_203.aux_decl_44 (le_of_lt (aux_lt_lem_790 s t s' t' c e j hj)) := by
  rw [AuxStruct155.aux_eq_lem_15066]
  exact aux_lem_22289 s t s' t' c e j hj _

private theorem eq_of_scheme_lem_535 {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eq_of_scheme_lem_306 {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem aux_lem_28861 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ) (hi : i ≤ t'.length) :
    auxDef_5935 s t s' t' c e i hi ≫ (AuxStruct155.auxDef_8847 s t (e.idx i)).hom =
      (AuxStruct155.auxDef_8847 s' t' i).hom ≫ e.map i hi :=
  eq_of_scheme_lem_535 (AuxStruct155.auxDef_8847 s' t' i).hom (e.map i hi)
    (AuxStruct155.auxDef_8847 s t (e.idx i))

private theorem comap_eq_of_scheme_lem_25 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem comap_eq_of_scheme_lem_5 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem comap_eq_of_scheme_lem_36 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem comap_lem_45 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (n : ℕ) :
    (s.auxDef_279 t).center (s.length + n) =
      (t.center n).comap (AuxStruct155.auxDef_8847 s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (AuxStruct155.comap_lem_33 s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (AuxStruct155.comap_lem_29 s t hlt) ?_
    exact comap_eq_of_scheme_lem_25 t hsub (AuxStruct155.aux_lem_5087 s t hlt)
      (AuxStruct155.aux_eq_lem_1351 s t k)

private theorem of_scheme_lem_146 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.auxDef_279 t').obj (s'.length + b) = (s'.auxDef_279 t').obj (s'.length + a))
    (h2 : (s.auxDef_279 t).obj (s.length + e.idx a) = W)
    (h2' : (s.auxDef_279 t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ auxDef_5935 s t s' t' c e a ha ≫ eqToHom h2 =
      auxDef_5935 s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem aux_lem_16716 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    auxDef_8734 s t s' t' c e j hj =
      eqToHom (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (aux_eq_lem_3183 s t s' t' c e j h) := dif_pos h

private theorem comap_lem_4 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.auxDef_279 t').auxDef_203.center j =
      ((s.auxDef_279 t).auxDef_203.center (auxDef_338 s t s' t' c e j)).comap
        (auxDef_8734 s t s' t' c e j (le_of_lt hj)) := by
  show (s'.auxDef_279 t').center j =
      ((s.auxDef_279 t).center (auxDef_338 s t s' t' c e j)).comap
        (auxDef_8734 s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.aux_lt_lem_329 j h
    have h_step_21249 : auxDef_338 s t s' t' c e j = c.idx j := aux_eq_lem_2745 s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.fld_176 j (by rw [AuxStruct155.aux_eq_lem_6695]; exact h)
    have h_step_52638 : (eqToHom (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_of_lt hci)).symm) ≫
          eqToHom (AuxStruct155.aux_eq_lem_461 s t (le_of_lt hci)) =
        eqToHom (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      eq_of_scheme_lem_306 _ _ _ _
    rw [aux_lem_16716 s t s' t' c e j (le_of_lt hj) h,
      comap_eq_of_scheme_lem_5 (s.auxDef_279 t) h_step_21249
        (eqToHom (AuxStruct155.aux_eq_lem_461 s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (aux_eq_lem_3183 s t s' t' c e j h)
        (AuxStruct155.aux_eq_lem_461 s t (le_of_lt hci)).symm,
      AuxStruct155.comap_eq_lem_34 s t hci, ← Scheme.IdealSheafData.comap_comp, h_step_52638,
      AuxStruct155.comap_eq_lem_34 s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have aux_sym_1561 : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have aux_sym_6565 : i < t'.length := by omega
    have h_step_55437 : i ≤ t'.length := le_of_lt aux_sym_6565
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : auxDef_338 s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [aux_eq_lem_8333 s t s' t' c e (s'.length + i) aux_sym_1561, hsub]
    have h_step_12755 : auxDef_8734 s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (aux_eq_lem_14282 s' t' (s'.length + i) aux_sym_1561) ≫
          auxDef_5935 s t s' t' c e (s'.length + i - s'.length)
            (aux_le_lem_6619 s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (aux_lem_17442 s t s' t' c e (s'.length + i) aux_sym_1561) :=
      dif_neg (not_lt.2 aux_sym_1561)
    have hshift := of_scheme_lem_146 s t s' t' c e hsub
      (aux_le_lem_6619 s' t' (s'.length + i) (le_of_lt hj)) h_step_55437
      (aux_eq_lem_14282 s' t' (s'.length + i) aux_sym_1561)
      (aux_lem_17442 s t s' t' c e (s'.length + i) aux_sym_1561)
      (congrArg (s.auxDef_279 t).obj hidx.symm)
    have h_step_30233 : auxDef_5935 s t s' t' c e i h_step_55437 ≫ (AuxStruct155.auxDef_8847 s t (e.idx i)).hom =
        (AuxStruct155.auxDef_8847 s' t' i).hom ≫ e.map i h_step_55437 :=
      aux_lem_28861 s t s' t' c e i h_step_55437
    have aux_sym_4296 : t'.center i = (t.center (e.idx i)).comap (e.map i h_step_55437) :=
      e.fld_176 i (by rw [AuxStruct155.aux_eq_lem_6695]; exact aux_sym_6565)
    rw [h_step_12755, hshift,
      comap_eq_of_scheme_lem_36 (s.auxDef_279 t) hidx.symm (auxDef_5935 s t s' t' c e i h_step_55437)
        (congrArg (s.auxDef_279 t).obj hidx.symm),
      comap_lem_45 s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, h_step_30233,
      comap_lem_45 s' t' i, aux_sym_4296]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem comap_ne_of_scheme_sheaf_lem {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (aux_sym_5952 : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := mem_of_scheme_sheaf_lem_17 J aux_sym_5952
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.ne_of_sheaf_lem_4 (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr h2)

private theorem comap_ne_of_scheme_sheaf_lem_2 {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (aux_sym_5952 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_ne_of_scheme_sheaf_lem (eqToIso h) J aux_sym_5952

private theorem aux_ne_lem_218 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.auxDef_279 t').auxDef_203.center j ≠ ⊤ := by
  show (s'.auxDef_279 t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have aux_sym_8036 : s'.center j ≠ ⊤ :=
      c.aux_sym_3232 j (by rw [AuxStruct155.aux_eq_lem_6695]; exact h)
    rw [AuxStruct155.comap_eq_lem_34 s' t' h]
    exact comap_ne_of_scheme_sheaf_lem_2 _ _ aux_sym_8036
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.aux_sym_3232 0 (by rw [AuxStruct155.aux_eq_lem_6695]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      comap_ne_of_scheme_sheaf_lem t'.isoZero.symm (t'.center 0) h0
    rw [AuxStruct155.comap_lem_33 s' t']
    exact comap_ne_of_scheme_sheaf_lem_2 _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have aux_sym_8036 : t'.center (j - s'.length) ≠ ⊤ :=
      e.aux_sym_3232 (j - s'.length) (by rw [AuxStruct155.aux_eq_lem_6695]; exact hsub)
    rw [AuxStruct155.comap_lem_29 s' t' h]
    exact comap_ne_of_scheme_sheaf_lem_2 _ _ aux_sym_8036

private theorem eq_of_scheme_lem_531 {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, h_step_53761⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem mem_of_scheme_lem_19 {Y : Scheme.{u}} (d : AuxStruct155 Y) (i : ℕ)
    (w : ↥(d.auxDef_203.auxDef_136 i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.auxDef_203.center i).support := by
  rw [AuxStruct155.aux_eq_lem_7835]
  exact hw

private theorem eq_of_scheme_lem_134 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length))
    (h1 : (s.auxDef_279 t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.auxDef_279 t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem of_scheme_lem_77 {Y : Scheme.{u}} (s : AuxStruct155 Y)
    (t : AuxStruct155 (s.obj s.length)) (n : ℕ) :
    (s.auxDef_279 t).proj (s.length + n) =
      (AuxStruct155.auxDef_8847 s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (AuxStruct155.auxDef_8847 s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (AuxStruct155.aux_eq_lem_15261 s t) ≫ s.proj s.length := by
        rw [of_scheme_lem_327, AuxStruct155.aux_eq_lem_45, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((AuxStruct155.aux_eq_lem_1094 s t (le_of_eq (Nat.add_zero s.length))).trans
        (eq_of_scheme_lem_134 s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.auxDef_279 t).proj (s.length + (n + 1)) =
          (s.auxDef_279 t).map (s.length + n) ≫ (s.auxDef_279 t).proj (s.length + n) :=
        AuxStruct155.aux_sym_4439 (s.auxDef_279 t) (s.length + n)
      rw [hs, ih, AuxStruct155.aux_lem_22865_assoc, ← Category.assoc (t.map n),
        ← AuxStruct155.aux_sym_4439]

private theorem aux_ne_lem_124 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) (i : ℕ)
    (hi : i < s.length + t.length)
    (h_step_43945 : ∀ j : ℕ, j < s'.length + t'.length → auxDef_338 s t s' t' c e j ≠ i)
    (z : ↥((s.auxDef_279 t).auxDef_203.auxDef_136 i)) (hz : z ∈ ((s.auxDef_279 t).auxDef_203.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.auxDef_279 t).auxDef_203.aux_sym_535 i).base z := by
  intro heq
  have aux_sym_1439 : z ∈ ((s.auxDef_279 t).center i).support := by
    rw [AuxStruct155.aux_eq_lem_7835] at hz
    exact hz
  have h_step_31975 : φ.base x' = ((s.auxDef_279 t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.auxDef_279 t).auxDef_203.auxDef_136 i ⟶ X => m.base z)
      (AuxStruct155.aux_eq_lem_9420 (s.auxDef_279 t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.auxDef_279 t).obj i = s.obj i := AuxStruct155.aux_eq_lem_461 s t (le_of_lt hlt)
    rw [AuxStruct155.comap_eq_lem_34 s t hlt] at aux_sym_1439
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp aux_sym_1439
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (h_step_31975.trans (congrArg (fun m : (s.auxDef_279 t).obj i ⟶ X => m.base z)
          (AuxStruct155.aux_eq_lem_1094 s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [AuxStruct155.aux_eq_lem_6695]
      exact hlt
    · intro j hj hji
      rw [AuxStruct155.aux_eq_lem_6695] at hj
      exact h_step_43945 j (by omega) ((aux_eq_lem_2745 s t s' t' c e j hj).trans hji)
    · exact mem_of_scheme_lem_19 s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (AuxStruct155.aux_eq_lem_9420 s i)).symm
  · have aux_sym_1561 : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [comap_lem_45 s t n] at aux_sym_1439
    have hzt : ((AuxStruct155.auxDef_8847 s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp aux_sym_1439
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((AuxStruct155.auxDef_8847 s t n).hom).base z)) :=
      (h_step_31975.trans (congrArg (fun m : (s.auxDef_279 t).obj (s.length + n) ⟶ X => m.base z)
          (of_scheme_lem_77 s t n))).trans rfl
    have aux_sym_4595 : (s.auxDef_203.aux_sym_535 s.auxDef_203.length).base
        ((t.proj n).base (((AuxStruct155.auxDef_8847 s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((AuxStruct155.auxDef_8847 s t n).hom).base z)))
        (AuxStruct155.aux_eq_lem_9420 s s.auxDef_203.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := eq_of_scheme_lem_531 c.aux_lem_13384
      ((t.proj n).base (((AuxStruct155.auxDef_8847 s t n).hom).base z)) x' aux_sym_4595
    refine e.omitted n ?_ ?_ (((AuxStruct155.auxDef_8847 s t n).hom).base z) ?_ a' ?_
    · rw [AuxStruct155.aux_eq_lem_6695]
      exact hn
    · intro m hm hmn
      rw [AuxStruct155.aux_eq_lem_6695] at hm
      refine h_step_43945 (s'.length + m) (by omega) ?_
      rw [aux_eq_lem_8333 s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact mem_of_scheme_lem_19 t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((AuxStruct155.auxDef_8847 s t n).hom).base z))
        (AuxStruct155.aux_eq_lem_9420 t n)).symm

def auxDef_279 (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (s' : AuxStruct155 X') (t' : AuxStruct155 (s'.obj s'.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    AuxNs4672 φ (s'.auxDef_279 t').auxDef_203 (s.auxDef_279 t).auxDef_203 where
  idx := auxDef_338 s t s' t' c e
  map := auxDef_8734 s t s' t' c e
  fld_128 := aux_eq_lem_14545 s t s' t' c e
  fld_1214 := aux_lt_lem_891 s t s' t' c e
  fld_1596 := aux_lt_lem_790 s t s' t' c e
  isPullback := aux_lem_12230 s t s' t' c e
  step := aux_lem_16552 s t s' t' c e
  fld_176 := comap_lem_4 s t s' t' c e
  aux_sym_3232 := aux_ne_lem_218 s t s' t' c e
  omitted := aux_ne_lem_124 s t s' t' c e

end h_step_20674

end AuxNs4672

theorem AuxNs3978.nonempty_of_scheme_lem_2 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : AuxStruct71 X'} {s : AuxStruct71 X} (h : AuxNs3978 φ s' s) :
    Nonempty (AuxNs4672 φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, aux_sym_5024, aux_sym_4296⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.aux_sym_535 (idx j))
    fld_128 := hlen
    fld_1214 := hlt
    fld_1596 := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    fld_176 := ?_
    aux_sym_3232 := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.aux_sym_535 (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.aux_sym_535 (idx j))) (s.aux_sym_535 (idx j)) φ :=
      AuxNs4672.of_scheme_lem_435 (e j hj)
        (IsPullback.of_hasPullback φ (s.aux_sym_535 (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have aux_sym_4074 : (s'.aux_sym_1013 j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.aux_sym_535 (idx j)) =
        ((e (j + 1) hj).hom ≫ s.schemeDef_5 φ hr) ≫ pullback.snd φ (s.aux_sym_535 (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.aux_sym_535 (idx j))) (aux_sym_5024 j hj hr)
    calc s'.aux_sym_1013 j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.aux_sym_535 (idx j)))
        = (s'.aux_sym_1013 j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.aux_sym_535 (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.schemeDef_5 φ hr) ≫
            pullback.snd φ (s.aux_sym_535 (idx j)) := aux_sym_4074
      _ = (e (j + 1) hj).hom ≫
            (s.schemeDef_5 φ hr ≫ pullback.snd φ (s.aux_sym_535 (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.aux_sym_535 (idx (j + 1))) ≫ s.aux_decl_44 hr) := by
              rw [AuxStruct71.of_scheme_lem_439]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.aux_sym_535 (idx (j + 1)))) ≫
            s.aux_decl_44 hr := (Category.assoc _ _ _).symm
  · exact aux_sym_4296
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_of_sheaf_lem_4 _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.aux_sym_535 (idx j))) = ⊤ :=
      (aux_sym_4296 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.aux_sym_535 (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.auxDef_136 j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi h_step_43945 z hz x' heq
    obtain ⟨w, _, aux_sym_5848⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support := by
      have hw : (pullback.snd φ (s.aux_sym_535 i)).base w ∈ (s.center i).support := by
        rw [aux_sym_5848]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact h_step_43945 j hj hji

theorem of_scheme_sheaf_lem_292 {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : AuxNs3839 p I m E)
    (T : AuxNs3839 (S.proj S.toAuxStruct155.length ≫ p) (S.ideal S.toAuxStruct155.length) m
      (S.boundary S.toAuxStruct155.length))
    (S' : AuxNs3839 p' I' m' E')
    (T' : AuxNs3839 (S'.proj S'.toAuxStruct155.length ≫ p') (S'.ideal S'.toAuxStruct155.length)
      m' (S'.boundary S'.toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u})
    (c : AuxNs4672 φ S'.toAuxStruct155.auxDef_203 S.toAuxStruct155.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 T'.toAuxStruct155.auxDef_203 T.toAuxStruct155.auxDef_203) :
    AuxNs3978 φ (S'.auxDef_279 T' hinv).auxDef_2183.toAuxStruct71
      (S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71 := by
  have C : AuxNs4672 φ (S'.toAuxStruct155.auxDef_279 T'.toAuxStruct155).auxDef_203
      (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203 :=
    AuxNs4672.auxDef_279 S.toAuxStruct155 T.toAuxStruct155 S'.toAuxStruct155 T'.toAuxStruct155 c e
  have h1 : (S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71 =
      (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 (S.auxDef_279 T hinv)
  have h2 : (S'.auxDef_279 T' hinv).auxDef_2183.toAuxStruct71 =
      (S'.toAuxStruct155.auxDef_279 T'.toAuxStruct155).auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 (S'.auxDef_279 T' hinv)
  rw [h1, h2]
  exact C.aux_lem_1567

theorem of_scheme_sheaf_lem_152 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : AuxNs3839 p I m E)
    (T : AuxNs3839 (S.proj S.toAuxStruct155.length ≫ p) (S.ideal S.toAuxStruct155.length) m
      (S.boundary S.toAuxStruct155.length))
    (S' : AuxNs3839 p' I' m' E')
    (T' : AuxNs3839 (S'.proj S'.toAuxStruct155.length ≫ p') (S'.ideal S'.toAuxStruct155.length)
      m' (S'.boundary S'.toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u})
    (c : AuxNs4672 φ S'.toAuxStruct155.auxDef_203 S.toAuxStruct155.auxDef_203)
    (e : AuxNs4672 c.auxDef_109 T'.toAuxStruct155.auxDef_203 T.toAuxStruct155.auxDef_203) :
    AuxNs3978 φ (S'.auxDef_279 T' hinv).auxDef_2183.toAuxStruct71
      (S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71 := by
  have C : AuxNs4672 φ (S'.toAuxStruct155.auxDef_279 T'.toAuxStruct155).auxDef_203
      (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203 :=
    AuxNs4672.auxDef_279 S.toAuxStruct155 T.toAuxStruct155 S'.toAuxStruct155 T'.toAuxStruct155 c e
  have h1 : (S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71 =
      (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 (S.auxDef_279 T hinv)
  have h2 : (S'.auxDef_279 T' hinv).auxDef_2183.toAuxStruct71 =
      (S'.toAuxStruct155.auxDef_279 T'.toAuxStruct155).auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 (S'.auxDef_279 T' hinv)
  rw [h1, h2]
  exact C.aux_lem_1567

end AuxNs6572

end
