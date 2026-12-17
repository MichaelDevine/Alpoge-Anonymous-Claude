import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListDefs2
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafListDefs11
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafList3
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem eq_of_scheme_sheaf_lem_339 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E) (i : ℕ) :
    s.auxDef_2183.toAuxStruct71.aux_sym_535 i = s.proj i :=
  (s.aux_eq_lem_14248 i).symm

theorem of_scheme_sheaf_lem_74 (F : AuxNs588.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (aux_sym_4484 : B.IdealSheafData) (aux_sym_8287 : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (h_step_14633 h_step_51993 : Q ⟶ Spec (CommRingCat.of k₂)) (h_step_40472 h_step_56040 : Q.IdealSheafData) (aux_sym_8533 h_step_4145 : ℕ)
    (h_step_19218 h_step_29178 : List Q.IdealSheafData)
    (hp : h_step_14633 = h_step_51993) (hI : h_step_40472 = h_step_56040) (hm : aux_sym_8533 = h_step_4145) (hE : h_step_19218 = h_step_29178)
    (h : AuxNs3978 q (F (AuxNs6492.mk k₂ Q h_step_14633 h_step_40472 aux_sym_8533 h_step_19218)).toAuxStruct71
        (F (AuxNs6492.mk k₁ B pB aux_sym_4484 aux_sym_8287 EB)).toAuxStruct71) :
    AuxNs3978 q (F (AuxNs6492.mk k₂ Q h_step_51993 h_step_56040 h_step_4145 h_step_29178)).toAuxStruct71
      (F (AuxNs6492.mk k₁ B pB aux_sym_4484 aux_sym_8287 EB)).toAuxStruct71 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem of_scheme_sheaf_lem_81 {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : AuxNs982.AuxNs526 (AuxNs6492.mk k X p₁ I₁ m₁ E₁)) :
    AuxNs982.AuxNs526 (AuxNs6492.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem AuxStruct155.eq_of_scheme_lem_142 {X : Scheme.{u}} (s : AuxStruct71 X) :
    (AuxStruct155.auxDef_8343 s).auxDef_203.length = s.length := by
  rw [AuxStruct155.aux_eq_lem_6695]
  rfl

private theorem eq_of_scheme_lem_529 {X : Scheme.{u}} (s : AuxStruct71 X) (j : ℕ) :
    (AuxStruct155.auxDef_8343 s).auxDef_203.auxDef_136 j = s.auxDef_136 j :=
  (AuxStruct155.aux_eq_lem_8245 _ j).trans (AuxStruct155.aux_eq_lem_5429 s j)

private theorem le_of_scheme_lem_71 {X : Scheme.{u}} (s : AuxStruct71 X) {j : ℕ}
    (hj : j ≤ (AuxStruct155.auxDef_8343 s).auxDef_203.length) : j ≤ s.length := by
  rw [AuxStruct155.eq_of_scheme_lem_142] at hj
  exact hj

private theorem le_of_scheme_lem_63 {X : Scheme.{u}} (s : AuxStruct71 X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (AuxStruct155.auxDef_8343 s).auxDef_203.length := by
  rw [AuxStruct155.eq_of_scheme_lem_142]
  exact hj

theorem AuxStruct155.eq_of_scheme_lem_412 {X : Scheme.{u}} (t : AuxStruct71 X) (j : ℕ) :
    (AuxStruct155.auxDef_8343 t).auxDef_203.aux_sym_535 j = t.aux_sym_535 j :=
  (AuxStruct155.aux_eq_lem_9420 (AuxStruct155.auxDef_8343 t) j).trans (AuxStruct155.aux_eq_lem_5169 t j)

namespace AuxNs4672

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : AuxStruct71 X'} {s : AuxStruct71 X}

private def auxDef_3993 (c : AuxNs4672 φ s' s) (j : ℕ)
    (hj : j ≤ (AuxStruct155.auxDef_8343 s').auxDef_203.length) :
    (AuxStruct155.auxDef_8343 s').auxDef_203.auxDef_136 j ⟶ (AuxStruct155.auxDef_8343 s).auxDef_203.auxDef_136 (c.idx j) :=
  eqToHom (eq_of_scheme_lem_529 s' j) ≫ c.map j (le_of_scheme_lem_71 s' hj) ≫
    eqToHom (eq_of_scheme_lem_529 s (c.idx j)).symm

private theorem aux_eq_lem_16498 (c : AuxNs4672 φ s' s) :
    c.idx (AuxStruct155.auxDef_8343 s').auxDef_203.length = (AuxStruct155.auxDef_8343 s).auxDef_203.length := by
  rw [AuxStruct155.eq_of_scheme_lem_142 s', AuxStruct155.eq_of_scheme_lem_142 s]
  exact c.fld_128

private theorem aux_lt_lem_357 (c : AuxNs4672 φ s' s) :
    ∀ j : ℕ, j < (AuxStruct155.auxDef_8343 s').auxDef_203.length →
      c.idx j < (AuxStruct155.auxDef_8343 s).auxDef_203.length := by
  intro j hj
  rw [AuxStruct155.eq_of_scheme_lem_142] at hj
  rw [AuxStruct155.eq_of_scheme_lem_142]
  exact c.fld_1214 j hj

private theorem aux_lt_lem_560 (c : AuxNs4672 φ s' s) :
    ∀ j : ℕ, j < (AuxStruct155.auxDef_8343 s').auxDef_203.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [AuxStruct155.eq_of_scheme_lem_142] at hj
  exact c.fld_1596 j hj

private theorem aux_eq_lem_8426 (c : AuxNs4672 φ s' s) (j : ℕ)
    (hj : j ≤ (AuxStruct155.auxDef_8343 s').auxDef_203.length) :
    auxDef_3993 c j hj = c.map j (le_of_scheme_lem_71 s' hj) := by
  show 𝟙 (s'.auxDef_136 j) ≫ c.map j (le_of_scheme_lem_71 s' hj) ≫ 𝟙 (s.auxDef_136 (c.idx j))
      = c.map j (le_of_scheme_lem_71 s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem of_scheme_lem_30 {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem aux_le_lem_7126 (c : AuxNs4672 φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (AuxStruct155.auxDef_8343 s').auxDef_203.length),
      IsPullback (auxDef_3993 c j hj) ((AuxStruct155.auxDef_8343 s').auxDef_203.aux_sym_535 j)
        ((AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_535 (c.idx j)) φ := by
  intro j hj
  exact of_scheme_lem_30 (aux_eq_lem_8426 c j hj).symm
    (AuxStruct155.eq_of_scheme_lem_412 s' j).symm
    (AuxStruct155.eq_of_scheme_lem_412 s (c.idx j)).symm rfl
    (c.isPullback j (le_of_scheme_lem_71 s' hj))

private theorem eq_of_scheme_lem_394 {W : Scheme.{u}} (t : AuxStruct71 W) {i i' : ℕ}
    (h : i ≤ i') : (AuxStruct155.auxDef_8343 t).aux_decl_44 h = t.aux_decl_44 h := by
  induction h with
  | refl =>
      have e1 : (AuxStruct155.auxDef_8343 t).aux_decl_44 (le_refl i) = 𝟙 ((AuxStruct155.auxDef_8343 t).obj i) := by
        rw [AuxStruct155.aux_eq_lem_3760]
      have e2 : t.aux_decl_44 (le_refl i) = 𝟙 (t.auxDef_136 i) := by
        rw [AuxStruct71.aux_eq_lem_14093]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have aux_sym_5060 : (AuxStruct155.auxDef_8343 t).aux_decl_44 (Nat.le_succ m) = t.aux_sym_1013 m :=
        (AuxStruct155.aux_eq_lem_14322 (AuxStruct155.auxDef_8343 t) m).trans (AuxStruct155.aux_eq_lem_8336 t m)
      have h1 : (AuxStruct155.auxDef_8343 t).aux_decl_44 (Nat.le_trans hm (Nat.le_succ m))
          = (AuxStruct155.auxDef_8343 t).aux_decl_44 (Nat.le_succ m) ≫ (AuxStruct155.auxDef_8343 t).aux_decl_44 hm :=
        (AuxStruct155.aux_eq_lem_271 (AuxStruct155.auxDef_8343 t) hm (Nat.le_succ m)).symm
      have h_step_30231 : (AuxStruct155.auxDef_8343 t).aux_decl_44 (Nat.le_succ m) ≫ (AuxStruct155.auxDef_8343 t).aux_decl_44 hm
          = t.aux_sym_1013 m ≫ (AuxStruct155.auxDef_8343 t).aux_decl_44 hm :=
        congrArg (fun f : t.auxDef_136 (m + 1) ⟶ t.auxDef_136 m => f ≫ (AuxStruct155.auxDef_8343 t).aux_decl_44 hm) aux_sym_5060
      have h2b : t.aux_sym_1013 m ≫ (AuxStruct155.auxDef_8343 t).aux_decl_44 hm
          = t.aux_sym_1013 m ≫ t.aux_decl_44 hm :=
        congrArg (fun g : t.auxDef_136 m ⟶ t.auxDef_136 i => t.aux_sym_1013 m ≫ g) ih
      have h3 : t.aux_sym_1013 m ≫ t.aux_decl_44 hm = t.aux_decl_44 (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [AuxStruct71.aux_eq_lem_9810]
        exact AuxStruct71.aux_eq_lem_9867 t hm (Nat.le_succ m)
      exact h1.trans (h_step_30231.trans (h2b.trans h3))

private theorem eq_of_scheme_lem_29 {W : Scheme.{u}} (t : AuxStruct71 W) {i i' : ℕ}
    (h : i ≤ i') : (AuxStruct155.auxDef_8343 t).auxDef_203.aux_decl_44 h = t.aux_decl_44 h :=
  (AuxStruct155.aux_eq_lem_16179 (AuxStruct155.auxDef_8343 t) h).trans (eq_of_scheme_lem_394 t h)

private theorem eq_of_scheme_lem_176 {W : Scheme.{u}} (t : AuxStruct71 W) (i : ℕ) :
    (AuxStruct155.auxDef_8343 t).auxDef_203.aux_sym_1013 i = t.aux_sym_1013 i :=
  (AuxStruct71.aux_eq_lem_9810 ((AuxStruct155.auxDef_8343 t).auxDef_203) i).trans
    ((eq_of_scheme_lem_29 t (Nat.le_succ i)).trans
      (AuxStruct71.aux_eq_lem_9810 t i).symm)

private theorem aux_lt_lem_1072 (c : AuxNs4672 φ s' s) :
    ∀ (j : ℕ) (hj : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length),
      (AuxStruct155.auxDef_8343 s').auxDef_203.aux_sym_1013 j ≫ auxDef_3993 c j (le_of_lt hj) =
        auxDef_3993 c (j + 1) hj ≫
          (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 (le_of_lt (aux_lt_lem_560 c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [AuxStruct155.eq_of_scheme_lem_142] at h
    exact h
  rw [aux_eq_lem_8426 c j (le_of_lt hj), aux_eq_lem_8426 c (j + 1) hj,
    eq_of_scheme_lem_176, eq_of_scheme_lem_29]
  exact c.step j hlt

private theorem of_scheme_lem_22 {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem comap_lt_lem (c : AuxNs4672 φ s' s) :
    ∀ (j : ℕ) (hj : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length),
      (AuxStruct155.auxDef_8343 s').auxDef_203.center j =
        ((AuxStruct155.auxDef_8343 s).auxDef_203.center (c.idx j)).comap (auxDef_3993 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (AuxStruct155.eq_of_scheme_lem_142 s'))
  have aux_sym_5060 : auxDef_3993 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    of_scheme_lem_22 (eq_of_scheme_lem_529 s' j) (eq_of_scheme_lem_529 s (c.idx j)).symm
      (c.map j (le_of_scheme_lem_71 s' (le_of_lt hj)))
  rw [aux_sym_5060]
  exact c.fld_176 j hj'

private theorem aux_lt_lem_671 (c : AuxNs4672 φ s' s) :
    ∀ j : ℕ, j < (AuxStruct155.auxDef_8343 s').auxDef_203.length →
      (AuxStruct155.auxDef_8343 s').auxDef_203.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (AuxStruct155.eq_of_scheme_lem_142 s'))
  exact c.aux_sym_3232 j hj'

private theorem aux_lt_lem_986 (c : AuxNs4672 φ s' s) :
    ∀ i : ℕ, i < (AuxStruct155.auxDef_8343 s).auxDef_203.length →
      (∀ j : ℕ, j < (AuxStruct155.auxDef_8343 s').auxDef_203.length → c.idx j ≠ i) →
      ∀ z : ↥((AuxStruct155.auxDef_8343 s).auxDef_203.auxDef_136 i),
        z ∈ ((AuxStruct155.auxDef_8343 s).auxDef_203.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_535 i).base z := by
  intro i hi h_step_43945 z hz x'
  have hi' : i < s.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142] at hi
    exact hi
  have h_step_11532 : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine h_step_43945 j ?_
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hj
  have h := c.omitted i hi' h_step_11532 z hz x'
  rw [AuxStruct155.eq_of_scheme_lem_412 s i]
  exact h

def toAuxStruct29 (c : AuxNs4672 φ s' s) :
    AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203 where
  idx := c.idx
  map := auxDef_3993 c
  fld_128 := aux_eq_lem_16498 c
  fld_1214 := aux_lt_lem_357 c
  fld_1596 := aux_lt_lem_560 c
  isPullback := aux_le_lem_7126 c
  step := aux_lt_lem_1072 c
  fld_176 := comap_lt_lem c
  aux_sym_3232 := aux_lt_lem_671 c
  omitted := aux_lt_lem_986 c

private def auxDef_6568
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203)
    (j : ℕ) (hj : j ≤ s'.length) : s'.auxDef_136 j ⟶ s.auxDef_136 (c.idx j) :=
  eqToHom (eq_of_scheme_lem_529 s' j).symm ≫ c.map j (le_of_scheme_lem_63 s' hj) ≫
    eqToHom (eq_of_scheme_lem_529 s (c.idx j))

private theorem aux_eq_lem_8053
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    c.idx s'.length = s.length := by
  have h := c.fld_128
  rw [AuxStruct155.eq_of_scheme_lem_142 s', AuxStruct155.eq_of_scheme_lem_142 s] at h
  exact h

private theorem aux_lt_lem_101
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hj
  have h := c.fld_1214 j hj'
  rw [AuxStruct155.eq_of_scheme_lem_142] at h
  exact h

private theorem aux_lt_lem_758
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.fld_1596 j ?_
  rw [AuxStruct155.eq_of_scheme_lem_142]
  exact hj

private theorem aux_eq_lem_15729
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203)
    (j : ℕ) (hj : j ≤ s'.length) :
    auxDef_6568 c j hj = c.map j (le_of_scheme_lem_63 s' hj) :=
  of_scheme_lem_22 (eq_of_scheme_lem_529 s' j).symm (eq_of_scheme_lem_529 s (c.idx j))
    (c.map j (le_of_scheme_lem_63 s' hj))

private theorem aux_le_lem_3749
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (auxDef_6568 c j hj) (s'.aux_sym_535 j) (s.aux_sym_535 (c.idx j)) φ := by
  intro j hj
  exact of_scheme_lem_30 (aux_eq_lem_15729 c j hj).symm (AuxStruct155.eq_of_scheme_lem_412 s' j)
    (AuxStruct155.eq_of_scheme_lem_412 s (c.idx j)) rfl
    (c.isPullback j (le_of_scheme_lem_63 s' hj))

private theorem aux_lt_lem_805
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.aux_sym_1013 j ≫ auxDef_6568 c j (le_of_lt hj) =
        auxDef_6568 c (j + 1) hj ≫ s.aux_decl_44 (le_of_lt (aux_lt_lem_758 c j hj)) := by
  intro j hj
  have hj' : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hj
  have key := c.step j hj'
  rw [eq_of_scheme_lem_176, eq_of_scheme_lem_29] at key
  rw [aux_eq_lem_15729 c j (le_of_lt hj), aux_eq_lem_15729 c (j + 1) hj]
  exact key

private theorem comap_lt_lem_2
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (auxDef_6568 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hj
  have aux_sym_5060 : auxDef_6568 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    of_scheme_lem_22 (eq_of_scheme_lem_529 s' j).symm (eq_of_scheme_lem_529 s (c.idx j))
      (c.map j (le_of_scheme_lem_63 s' (le_of_lt hj)))
  rw [aux_sym_5060]
  exact c.fld_176 j hj'

private theorem aux_lt_lem_960
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (AuxStruct155.auxDef_8343 s').auxDef_203.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hj
  exact c.aux_sym_3232 j hj'

private theorem aux_lt_lem_571
    (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.auxDef_136 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.aux_sym_535 i).base z := by
  intro i hi h_step_43945 z hz x'
  have hi' : i < (AuxStruct155.auxDef_8343 s).auxDef_203.length := by
    rw [AuxStruct155.eq_of_scheme_lem_142]
    exact hi
  have h_step_11532 : ∀ j : ℕ, j < (AuxStruct155.auxDef_8343 s').auxDef_203.length → c.idx j ≠ i := by
    intro j hj
    refine h_step_43945 j ?_
    rw [AuxStruct155.eq_of_scheme_lem_142] at hj
    exact hj
  have h := c.omitted i hi' h_step_11532 z hz x'
  rw [AuxStruct155.eq_of_scheme_lem_412 s i] at h
  exact h

def auxDef_2187 (c : AuxNs4672 φ (AuxStruct155.auxDef_8343 s').auxDef_203 (AuxStruct155.auxDef_8343 s).auxDef_203) :
    AuxNs4672 φ s' s where
  idx := c.idx
  map := auxDef_6568 c
  fld_128 := aux_eq_lem_8053 c
  fld_1214 := aux_lt_lem_101 c
  fld_1596 := aux_lt_lem_758 c
  isPullback := aux_le_lem_3749 c
  step := aux_lt_lem_805 c
  fld_176 := comap_lt_lem_2 c
  aux_sym_3232 := aux_lt_lem_960 c
  omitted := aux_lt_lem_571 c

end AuxNs4672

end AuxNs6572

end
