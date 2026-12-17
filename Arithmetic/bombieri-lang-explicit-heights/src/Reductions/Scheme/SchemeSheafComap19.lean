import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs4672

variable {X X' : Scheme.{u}}

def auxDef_6961 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem aux_eq_zero_lem_1336 (f : ℕ → ℕ) : auxDef_6961 f 0 = 0 := rfl

@[simp] theorem aux_eq_lem_2551 (f : ℕ → ℕ) (n : ℕ) : auxDef_6961 f (n + 1) = f n + 1 := rfl

def auxDef_13665 (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem aux_eq_lem_1762 (f : ℕ → ℕ) (j : ℕ) : auxDef_13665 f j = f j + 1 := rfl

private theorem eq_of_sheaf_lem_31 (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (d : AuxStruct155 X) : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 0 = X :=
  (AuxStruct155.aux_eq_lem_8245 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0).trans
    (AuxStruct155.aux_eq_lem_6963 Z aux_sym_5944 d)

private theorem eq_of_sheaf_lem_36 (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (d : AuxStruct155 X) (n : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 (n + 1) = d.auxDef_203.auxDef_136 n :=
  (AuxStruct155.aux_eq_lem_8245 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (n + 1)).trans
    ((AuxStruct155.aux_eq_lem_2143 Z aux_sym_5944 d n).trans (AuxStruct155.aux_eq_lem_8245 d n).symm)

private theorem eq_of_sheaf_lem_26 (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (d : AuxStruct155 X) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length = d.auxDef_203.length + 1 := by
  rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_eq_lem_6169, AuxStruct155.aux_eq_lem_6695]

private theorem le_of_sheaf_lem_20 (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (d : AuxStruct155 X) (n : ℕ)
    (h : n + 1 ≤ (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length) : n ≤ d.auxDef_203.length := by
  rw [eq_of_sheaf_lem_26] at h
  omega

private def sheafComapDef_13 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length →
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.auxDef_136 j ⟶
        (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 (auxDef_6961 c.idx j))
  | 0, _ =>
      eqToHom (eq_of_sheaf_lem_31 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (eq_of_sheaf_lem_31 Z aux_sym_5944 d).symm
  | (n + 1), h =>
      eqToHom (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n) ≫
        c.map n (le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx n)).symm

private theorem comap_of_sheaf_lem_8 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) :
    auxDef_6961 c.idx (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length =
      (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length := by
  rw [eq_of_sheaf_lem_26, eq_of_sheaf_lem_26, aux_eq_lem_2551, c.fld_128]

private theorem lt_of_sheaf_comap_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    auxDef_6961 c.idx j < (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length := by
  have hlen' := eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
  have hlen := eq_of_sheaf_lem_26 Z aux_sym_5944 d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [aux_eq_zero_lem_1336]
      omega
  | succ n =>
      have hn : n < d'.auxDef_203.length := by omega
      have hc := c.fld_1214 n hn
      simp only [aux_eq_lem_2551]
      omega

private theorem lt_of_sheaf_comap_lem {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (h_step_49590 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    auxDef_6961 c.idx j < auxDef_6961 c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [aux_eq_zero_lem_1336, aux_eq_lem_2551]
      omega
  | succ n =>
      have hn : n < d'.auxDef_203.length := by
        rw [eq_of_sheaf_lem_26] at hj
        omega
      have aux_sym_5024 : c.idx n < c.idx (n + 1) := c.fld_1596 n hn
      simp only [aux_eq_lem_2551]
      omega

private theorem eq_of_scheme_sheaf_lem_208 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (n : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [AuxStruct155.aux_sym_4439 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0,
        AuxStruct155.aux_eq_lem_16526 Z aux_sym_5944 d,
        AuxStruct155.aux_eq_lem_45 (AuxStruct155.sheaf_aux Z aux_sym_5944 d)]
      exact (Category.comp_id _).trans (AuxStruct155.aux_eq_lem_45 d).symm
  | succ m ih =>
      rw [AuxStruct155.aux_sym_4439 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (m + 1),
        AuxStruct155.aux_eq_lem_8395 Z aux_sym_5944 d m, ih]
      exact (AuxStruct155.aux_sym_4439 d m).symm

private theorem eq_of_scheme_sheaf_lem_109 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 0 = 𝟙 Y :=
  (AuxStruct155.aux_eq_lem_9420 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0).trans
    ((AuxStruct155.aux_eq_lem_45 (AuxStruct155.sheaf_aux Z aux_sym_5944 d)).trans rfl)

private theorem eq_of_scheme_sheaf_lem_271 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (n : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (n + 1) = d.auxDef_203.aux_sym_535 n :=
  (AuxStruct155.aux_eq_lem_9420 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (n + 1)).trans
    ((eq_of_scheme_sheaf_lem_208 Z aux_sym_5944 d n).trans (AuxStruct155.aux_eq_lem_9420 d n).symm)

private theorem eq_of_scheme_lem_400 {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem eq_of_sheaf_comap_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    sheafComapDef_13 c Z aux_sym_5944 hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem eq_of_sheaf_comap_lem_4 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length)
    (hn : n ≤ d'.auxDef_203.length) :
    sheafComapDef_13 c Z aux_sym_5944 hZ' (n + 1) h = c.map n hn := by
  show eqToHom (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n) ≫
      c.map n (le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n h) ≫
      eqToHom (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx n)).symm = c.map n hn
  exact eq_of_scheme_lem_400 (c.map n hn) (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n)
    (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx n)).symm

private theorem comap_of_sheaf_lem_10 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    IsPullback (sheafComapDef_13 c Z aux_sym_5944 hZ' 0 hj)
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_535 0)
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_6961 c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : sheafComapDef_13 c Z aux_sym_5944 hZ' 0 hj = φ := eq_of_sheaf_comap_lem_2 c Z aux_sym_5944 hZ' hj
  have h2 : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_535 0 = 𝟙 X' :=
    eq_of_scheme_sheaf_lem_109 (Z.comap φ) hZ' d'
  have h3 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_6961 c.idx 0) = 𝟙 X :=
    eq_of_scheme_sheaf_lem_109 Z aux_sym_5944 d
  rw [h1, h2, h3]
  exact key

private theorem comap_of_sheaf_lem_9 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    IsPullback (sheafComapDef_13 c Z aux_sym_5944 hZ' (n + 1) hj)
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_535 (n + 1))
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_6961 c.idx (n + 1))) φ := by
  have h1 : sheafComapDef_13 c Z aux_sym_5944 hZ' (n + 1) hj =
      c.map n (le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n hj) :=
    eq_of_sheaf_comap_lem_4 c Z aux_sym_5944 hZ' n hj (le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n hj)
  have h2 : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_535 (n + 1) =
      d'.auxDef_203.aux_sym_535 n := eq_of_scheme_sheaf_lem_271 (Z.comap φ) hZ' d' n
  have h3 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_6961 c.idx (n + 1)) =
      d.auxDef_203.aux_sym_535 (c.idx n) := eq_of_scheme_sheaf_lem_271 Z aux_sym_5944 d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n hj)

private theorem comap_of_sheaf_lem_14 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    IsPullback (sheafComapDef_13 c Z aux_sym_5944 hZ' j hj)
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_535 j)
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_6961 c.idx j)) φ := by
  cases j with
  | zero => exact comap_of_sheaf_lem_10 c Z aux_sym_5944 hZ' _
  | succ n => exact comap_of_sheaf_lem_9 c Z aux_sym_5944 hZ' n _

private theorem eq_of_scheme_lem_222 {A' B' A B Y' Y V' V : Scheme.{u}}
    (h_step_13168 : A' = Y') (h_step_44587 : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {aux_sym_6736 : B' ⟶ B} {aux_sym_7689 : B ⟶ A}
    (aux_sym_9303 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq aux_sym_6736 m) (h_step_2433 : HEq aux_sym_7689 s) :
    L1 ≫ L2 = aux_sym_6736 ≫ aux_sym_7689 := by
  subst h_step_13168
  subst h_step_44587
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq aux_sym_9303
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : aux_sym_6736 = m := eq_of_heq hR1
  have h4 : aux_sym_7689 = s := eq_of_heq h_step_2433
  rw [h1, h2, h3, h4, hw]

private theorem eq_of_scheme_sheaf_lem_212 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (n : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_1013 (n + 1) = d.auxDef_203.aux_sym_1013 n := by
  rw [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_8395]

private theorem eq_of_scheme_sheaf_lem_73 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_1013 0 = d.auxDef_203.aux_sym_535 0 := by
  rw [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_16526, AuxStruct71.aux_eq_lem_621,
    AuxStruct155.aux_eq_lem_10791]

private theorem of_scheme_sheaf_lem_248 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (m : ℕ) (h : 0 ≤ m) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 h =
      (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 m := by
  rw [AuxStruct71.aux_eq_lem_8889, AuxStruct155.aux_eq_lem_10791, AuxStruct155.aux_eq_lem_14726,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem eq_of_scheme_sheaf_lem_5 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 h = d.auxDef_203.aux_decl_44 h' :=
  ((AuxStruct71.aux_eq_lem_9810 (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 (n + 1)).symm.trans
      (eq_of_scheme_sheaf_lem_212 Z aux_sym_5944 d n)).trans
    (AuxStruct71.aux_eq_lem_9810 d.auxDef_203 n)

private theorem eq_of_scheme_sheaf_lem_125 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 h = d.auxDef_203.aux_decl_44 hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (AuxStruct71.aux_eq_lem_12019 (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 h).trans
        (AuxStruct71.aux_eq_lem_12019 d.auxDef_203 (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 (Nat.add_le_add_right hm 1) =
          d.auxDef_203.aux_decl_44 hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 (Nat.le_succ (m + 1)) =
          d.auxDef_203.aux_decl_44 (Nat.le_succ m) :=
        eq_of_scheme_sheaf_lem_5 Z aux_sym_5944 d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have aux_sym_7858 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 h =
          (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 (Nat.le_succ (m + 1)) ≫
            (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44 (Nat.add_le_add_right hm 1) :=
        (AuxStruct71.aux_eq_lem_9867 (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [aux_sym_7858, e1, e2]
      exact AuxStruct71.aux_eq_lem_9867 d.auxDef_203 hm (Nat.le_succ m)

private theorem comap_of_sheaf_lem_3 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.aux_sym_1013 j ≫
        sheafComapDef_13 c Z aux_sym_5944 hZ' j (le_of_lt hj) =
      sheafComapDef_13 c Z aux_sym_5944 hZ' (j + 1) hj ≫
        (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44
          (le_of_lt (lt_of_sheaf_comap_lem c Z aux_sym_5944 hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.auxDef_203.length := Nat.zero_le _
      refine eq_of_scheme_lem_222 (eq_of_sheaf_lem_31 (Z.comap φ) hZ' d')
        (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' 0)
        (eq_of_sheaf_lem_31 Z aux_sym_5944 d)
        (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (eq_of_scheme_sheaf_lem_73 (Z.comap φ) hZ' d')
      · exact heq_of_eq (eq_of_sheaf_comap_lem_2 c Z aux_sym_5944 hZ' (le_of_lt hj))
      · exact heq_of_eq (eq_of_sheaf_comap_lem_4 c Z aux_sym_5944 hZ' 0 hj hlen)
      · exact heq_of_eq ((of_scheme_sheaf_lem_248 Z aux_sym_5944 d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (eq_of_scheme_sheaf_lem_271 Z aux_sym_5944 d (c.idx 0)))
  | succ n =>
      have hn : n < d'.auxDef_203.length := by
        have hlen := eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
        omega
      refine eq_of_scheme_lem_222 (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n)
        (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' (n + 1))
        (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx n))
        (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (eq_of_scheme_sheaf_lem_212 (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (eq_of_sheaf_comap_lem_4 c Z aux_sym_5944 hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (eq_of_sheaf_comap_lem_4 c Z aux_sym_5944 hZ' (n + 1) hj hn)
      · exact heq_of_eq (eq_of_scheme_sheaf_lem_125 Z aux_sym_5944 d (le_of_lt (c.fld_1596 n hn))
          (Nat.add_le_add_right (le_of_lt (c.fld_1596 n hn)) 1))

private theorem comap_eq_of_scheme_sheaf_lem_50 {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (aux_sym_10635 : B'.IdealSheafData)
    (h_step_29992 : HEq aux_sym_10635 J) (hJ' : HEq J' K) :
    J' = aux_sym_10635.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : aux_sym_10635 = J := eq_of_heq h_step_29992
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem comap_of_sheaf_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center j =
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (auxDef_6961 c.idx j)).comap
        (sheafComapDef_13 c Z aux_sym_5944 hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine comap_eq_of_scheme_sheaf_lem_50 (eq_of_sheaf_lem_31 (Z.comap φ) hZ' d')
        (eq_of_sheaf_lem_31 Z aux_sym_5944 d).symm φ Z (Z.comap φ) rfl
        ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center 0)
        ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center 0) ?_ ?_
      · exact heq_of_eq ((AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0).trans
          (AuxStruct155.aux_eq_lem_579 Z aux_sym_5944 d))
      · exact heq_of_eq
          ((AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d') 0).trans
            (AuxStruct155.aux_eq_lem_579 (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length
          = d'.auxDef_203.length + 1 := eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
      have hn' : n < d'.auxDef_203.length := by omega
      refine comap_eq_of_scheme_sheaf_lem_50 (eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n)
        (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.auxDef_203.center (c.idx n)) (d'.auxDef_203.center n) (c.fld_176 n hn')
        ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center (n + 1))
        ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (c.idx n + 1)).trans
            ((AuxStruct155.aux_eq_lem_362 Z aux_sym_5944 d (c.idx n)).trans
              (AuxStruct155.aux_eq_lem_7835 d (c.idx n)).symm))
      · exact heq_of_eq
          ((AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d') (n + 1)).trans
            ((AuxStruct155.aux_eq_lem_362 (Z.comap φ) hZ' d' n).trans
              (AuxStruct155.aux_eq_lem_7835 d' n).symm))

private theorem comap_ne_of_sheaf_lem {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (h_step_49590 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (aux_sym_8036 : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center j ≠ ⊤ := by
  have hlen : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length = d'.auxDef_203.length + 1 :=
    eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center 0 = Z.comap φ :=
        (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d') 0).trans
          (AuxStruct155.aux_eq_lem_579 (Z.comap φ) hZ' d')
      intro htop
      exact aux_sym_8036 (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.auxDef_203.length := by omega
      have h1 : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center (n + 1) =
          d'.auxDef_203.center n :=
        (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d') (n + 1)).trans
          ((AuxStruct155.aux_eq_lem_362 (Z.comap φ) hZ' d' n).trans
            (AuxStruct155.aux_eq_lem_7835 d' n).symm)
      intro htop
      exact c.aux_sym_3232 n hn (h1.symm.trans htop)

private theorem eq_of_scheme_sheaf_lem_258 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) (n : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (n + 1) = d.auxDef_203.center n :=
  (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (n + 1)).trans
    ((AuxStruct155.aux_eq_lem_362 Z aux_sym_5944 d n).trans (AuxStruct155.aux_eq_lem_7835 d n).symm)

private theorem ne_of_sheaf_comap_lem_3 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length)
    (h_step_43945 : ∀ j : ℕ, j < (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length →
      auxDef_6961 c.idx j ≠ i)
    (z : ↥((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 i))
    (hz : z ∈ ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 i).base z := by
  have hlen' : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length = d'.auxDef_203.length + 1 :=
    eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
  have hlen : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length = d.auxDef_203.length + 1 :=
    eq_of_sheaf_lem_26 Z aux_sym_5944 d
  have h0 : auxDef_6961 c.idx 0 ≠ i := h_step_43945 0 (by omega)
  rw [aux_eq_zero_lem_1336] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.auxDef_203.length := by omega
  have h_step_11532 : ∀ m : ℕ, m < d'.auxDef_203.length → c.idx m ≠ n := by
    intro m hm hmn
    exact h_step_43945 (m + 1) (by omega) (by rw [aux_eq_lem_2551, hmn])
  have aux_sym_1439 : z ∈ (d.auxDef_203.center n).support := by
    have hz2 := hz
    rw [eq_of_scheme_sheaf_lem_258 Z aux_sym_5944 d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn h_step_11532 z aux_sym_1439 x' ?_
  rw [← eq_of_scheme_sheaf_lem_271 Z aux_sym_5944 d n]
  exact heq

def sheaf_aux {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (aux_sym_8036 : Z.comap φ ≠ ⊤) :
    AuxNs4672 φ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203
      (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 where
  idx := auxDef_6961 c.idx
  map := sheafComapDef_13 c Z aux_sym_5944 hZ'
  fld_128 := comap_of_sheaf_lem_8 c Z aux_sym_5944 hZ'
  fld_1214 := lt_of_sheaf_comap_lem_2 c Z aux_sym_5944 hZ'
  fld_1596 := lt_of_sheaf_comap_lem c Z aux_sym_5944 hZ'
  isPullback := comap_of_sheaf_lem_14 c Z aux_sym_5944 hZ'
  step := comap_of_sheaf_lem_3 c Z aux_sym_5944 hZ'
  fld_176 := comap_of_sheaf_lem_2 c Z aux_sym_5944 hZ'
  aux_sym_3232 := comap_ne_of_sheaf_lem c Z aux_sym_5944 hZ' aux_sym_8036
  omitted := ne_of_sheaf_comap_lem_3 c Z aux_sym_5944 hZ'

private def sheafDef_12 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.auxDef_203.length) :
    d'.auxDef_203.auxDef_136 j ⟶ (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 (auxDef_13665 c.idx j) :=
  c.map j hj ≫ eqToHom (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx j)).symm

private theorem eq_of_sheaf_lem_42 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) :
    auxDef_13665 c.idx d'.auxDef_203.length = (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length := by
  rw [aux_eq_lem_1762, eq_of_sheaf_lem_26, c.fld_128]

private theorem lt_of_sheaf_lem {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j < d'.auxDef_203.length) :
    auxDef_13665 c.idx j < (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length := by
  have hlen : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length = d.auxDef_203.length + 1 :=
    eq_of_sheaf_lem_26 Z aux_sym_5944 d
  have hc : c.idx j < d.auxDef_203.length := c.fld_1214 j hj
  rw [hlen, aux_eq_lem_1762]
  omega

private theorem lt_of_sheaf_lem_7 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (h_step_49590 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j < d'.auxDef_203.length) :
    auxDef_13665 c.idx j < auxDef_13665 c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.fld_1596 j hj
  simp only [aux_eq_lem_1762]
  omega

private theorem of_sheaf_lem_13 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.auxDef_203.length) :
    IsPullback (sheafDef_12 c Z aux_sym_5944 j hj) (d'.auxDef_203.aux_sym_535 j)
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_13665 c.idx j)) φ := by
  have h1 : sheafDef_12 c Z aux_sym_5944 j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.auxDef_203.auxDef_136 (c.idx j)) = c.map j hj
    simp
  have h2 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 (auxDef_13665 c.idx j) =
      d.auxDef_203.aux_sym_535 (c.idx j) := eq_of_scheme_sheaf_lem_271 Z aux_sym_5944 d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem eq_of_scheme_lem_237 {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem eq_of_sheaf_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.auxDef_203.length) :
    sheafDef_12 c Z aux_sym_5944 j hj = c.map j hj :=
  eq_of_scheme_lem_237 (c.map j hj) (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx j)).symm

private theorem of_sheaf_lem_27 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j < d'.auxDef_203.length) :
    d'.auxDef_203.aux_sym_1013 j ≫ sheafDef_12 c Z aux_sym_5944 j (le_of_lt hj) =
      sheafDef_12 c Z aux_sym_5944 (j + 1) hj ≫
        (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44
          (le_of_lt (lt_of_sheaf_lem_7 c Z aux_sym_5944 j hj)) := by
  have h1 : sheafDef_12 c Z aux_sym_5944 j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    eq_of_sheaf_lem_2 c Z aux_sym_5944 j (le_of_lt hj)
  have h2 : sheafDef_12 c Z aux_sym_5944 (j + 1) hj = c.map (j + 1) hj :=
    eq_of_sheaf_lem_2 c Z aux_sym_5944 (j + 1) hj
  have h_step_7145 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_decl_44
        (le_of_lt (lt_of_sheaf_lem_7 c Z aux_sym_5944 j hj)) =
      d.auxDef_203.aux_decl_44 (le_of_lt (c.fld_1596 j hj)) :=
    eq_of_scheme_sheaf_lem_125 Z aux_sym_5944 d (le_of_lt (c.fld_1596 j hj))
      (le_of_lt (lt_of_sheaf_lem_7 c Z aux_sym_5944 j hj))
  rw [h1, h2, h_step_7145]
  exact c.step j hj

private theorem comap_eq_of_scheme_sheaf_lem_78 {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (aux_sym_5952 : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq aux_sym_5952
  subst h1
  rw [hK]
  simp

private theorem comap_of_sheaf_lem_18 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (j : ℕ) (hj : j < d'.auxDef_203.length) :
    d'.auxDef_203.center j =
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (auxDef_13665 c.idx j)).comap
        (sheafDef_12 c Z aux_sym_5944 j (le_of_lt hj)) := by
  have hc : d'.auxDef_203.center j =
      (d.auxDef_203.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.fld_176 j hj
  have aux_sym_5952 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (c.idx j + 1) =
      d.auxDef_203.center (c.idx j) :=
    (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (c.idx j + 1)).trans
      ((AuxStruct155.aux_eq_lem_362 Z aux_sym_5944 d (c.idx j)).trans
        (AuxStruct155.aux_eq_lem_7835 d (c.idx j)).symm)
  show d'.auxDef_203.center j =
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx j)).symm)
  exact comap_eq_of_scheme_sheaf_lem_78 (eq_of_sheaf_lem_36 Z aux_sym_5944 d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.auxDef_203.center (c.idx j))
    ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (c.idx j + 1))
    (d'.auxDef_203.center j) hc (heq_of_eq aux_sym_5952)

private theorem ne_of_sheaf_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (_Z : X.IdealSheafData)
    (h_step_49590 : AuxNs5124 (𝟙 X) _Z) (j : ℕ) (hj : j < d'.auxDef_203.length) :
    d'.auxDef_203.center j ≠ ⊤ := c.aux_sym_3232 j hj

private theorem ne_of_sheaf_comap_lem_2 {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length)
    (h_step_43945 : ∀ j : ℕ, j < d'.auxDef_203.length → auxDef_13665 c.idx j ≠ i)
    (z : ↥((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 i))
    (hz : z ∈ ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 i).base z := by
  have hlen : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.length = d.auxDef_203.length + 1 :=
    eq_of_sheaf_lem_26 Z aux_sym_5944 d
  cases i with
  | zero =>
      intro heq
      have hc0 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center 0 = Z :=
        (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0).trans
          (AuxStruct155.aux_eq_lem_579 Z aux_sym_5944 d)
      have h_step_1294 : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_535 0 = 𝟙 X :=
        eq_of_scheme_sheaf_lem_109 Z aux_sym_5944 d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact h_step_1294
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_of_sheaf_lem_4
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.auxDef_203.length := by omega
      have h_step_11532 : ∀ m : ℕ, m < d'.auxDef_203.length → c.idx m ≠ n := by
        intro m hm hmn
        exact h_step_43945 m hm (by rw [aux_eq_lem_1762, hmn])
      have aux_sym_1439 : z ∈ (d.auxDef_203.center n).support := by
        have hz2 := hz
        rw [eq_of_scheme_sheaf_lem_258 Z aux_sym_5944 d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn h_step_11532 z aux_sym_1439 x' ?_
      rw [← eq_of_scheme_sheaf_lem_271 Z aux_sym_5944 d n]
      exact heq

def sheaf_comap_aux {φ : X' ⟶ X} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : AuxNs4672 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    AuxNs4672 φ d'.auxDef_203 (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 where
  idx := auxDef_13665 c.idx
  map := sheafDef_12 c Z aux_sym_5944
  fld_128 := eq_of_sheaf_lem_42 c Z aux_sym_5944
  fld_1214 := lt_of_sheaf_lem c Z aux_sym_5944
  fld_1596 := lt_of_sheaf_lem_7 c Z aux_sym_5944
  isPullback := of_sheaf_lem_13 c Z aux_sym_5944
  step := of_sheaf_lem_27 c Z aux_sym_5944
  fld_176 := comap_of_sheaf_lem_18 c Z aux_sym_5944
  aux_sym_3232 := ne_of_sheaf_lem_2 c Z aux_sym_5944
  omitted := ne_of_sheaf_comap_lem_2 c Z aux_sym_5944 htop

end AuxNs4672

theorem AuxNs3978.sheaf_aux {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (h : AuxNs3978 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) (aux_sym_8036 : Z.comap φ ≠ ⊤) :
    AuxNs3978 φ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203
      (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 := by
  obtain ⟨c⟩ := h.nonempty_of_scheme_lem_2
  exact (c.sheaf_aux Z aux_sym_5944 hZ' aux_sym_8036).aux_lem_1567

theorem AuxNs3978.sheaf_comap_aux {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (h : AuxNs3978 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    AuxNs3978 φ d'.auxDef_203 (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 := by
  obtain ⟨c⟩ := h.nonempty_of_scheme_lem_2
  exact (c.sheaf_comap_aux Z aux_sym_5944 htop).aux_lem_1567

private def schemeSheafComapDef_28 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.auxDef_203.length → (d'.auxDef_203.auxDef_136 i ⟶ d.auxDef_203.auxDef_136 i)) :
    ∀ i : ℕ, i ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length →
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.auxDef_136 i ⟶
        (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.auxDef_136 i)
  | 0, _ =>
      eqToHom (AuxNs4672.eq_of_sheaf_lem_31 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (AuxNs4672.eq_of_sheaf_lem_31 Z aux_sym_5944 d).symm
  | (n + 1), h =>
      eqToHom (AuxNs4672.eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n) ≫
        σ n (AuxNs4672.le_of_sheaf_lem_20 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (AuxNs4672.eq_of_sheaf_lem_36 Z aux_sym_5944 d n).symm

private theorem eq_of_scheme_sheaf_lem_391 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.auxDef_203.length → (d'.auxDef_203.auxDef_136 i ⟶ d.auxDef_203.auxDef_136 i))
    (h : 0 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length) :
    schemeSheafComapDef_28 φ Z aux_sym_5944 hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem eq_of_scheme_sheaf_lem_151 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.auxDef_203.length → (d'.auxDef_203.auxDef_136 i ⟶ d.auxDef_203.auxDef_136 i)) (n : ℕ)
    (h : n + 1 ≤ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length)
    (hn : n ≤ d'.auxDef_203.length) :
    schemeSheafComapDef_28 φ Z aux_sym_5944 hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.auxDef_203.auxDef_136 n) ≫ σ n hn ≫ 𝟙 (d.auxDef_203.auxDef_136 n) = σ n hn
  simp

private theorem eq_of_scheme_sheaf_lem_156 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.isoZero.hom = 𝟙 Y := by
  rw [AuxStruct155.aux_eq_lem_10791, AuxStruct155.aux_eq_lem_14726, Iso.refl_hom]

private theorem eq_of_scheme_lem_41 {A B P Q : Scheme.{u}} (aux_sym_2418 : P = A) (aux_sym_1855 : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (aux_sym_5952 : HEq J (𝟙 A)) :
    (eqToHom aux_sym_2418 ≫ ψ ≫ eqToHom aux_sym_1855.symm) ≫ I = J ≫ ψ := by
  subst aux_sym_2418
  subst aux_sym_1855
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq aux_sym_5952
  rw [h1, h2]
  simp

private theorem eq_of_scheme_sheaf_lem_107 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.aux_sym_1013 0 = d.auxDef_203.isoZero.hom := by
  rw [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_16526, AuxStruct155.aux_eq_lem_10791]

private theorem aux_eq_lem_579 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 Y) Z) (d : AuxStruct155 Y) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center 0 = Z :=
  (AuxStruct155.aux_eq_lem_7835 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0).trans
    (AuxStruct155.aux_eq_lem_579 Z aux_sym_5944 d)

private theorem of_scheme_lem_30 {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem AuxNs1146.sheaf_aux {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (h : AuxNs1146 φ d'.auxDef_203 d.auxDef_203) (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X') (Z.comap φ)) :
    AuxNs1146 φ (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203
      (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 := by
  obtain ⟨hlen, σ, h0, hpb, aux_sym_4296⟩ := h
  refine ⟨?_, schemeSheafComapDef_28 φ Z aux_sym_5944 hZ' σ, ?_, ?_, ?_⟩
  · rw [AuxNs4672.eq_of_sheaf_lem_26 (Z.comap φ) hZ' d',
      AuxNs4672.eq_of_sheaf_lem_26 Z aux_sym_5944 d, hlen]
  · exact eq_of_scheme_lem_41
      (AuxNs4672.eq_of_sheaf_lem_31 (Z.comap φ) hZ' d')
      (AuxNs4672.eq_of_sheaf_lem_31 Z aux_sym_5944 d) φ
      ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.isoZero.hom)
      ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.isoZero.hom)
      (heq_of_eq (eq_of_scheme_sheaf_lem_156 Z aux_sym_5944 d))
      (heq_of_eq (eq_of_scheme_sheaf_lem_156 (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.auxDef_203.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.auxDef_203.isoZero.hom d.auxDef_203.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact of_scheme_lem_30 (eq_of_scheme_sheaf_lem_151 φ Z aux_sym_5944 hZ' σ 0 hi hz)
          (eq_of_scheme_sheaf_lem_107 (Z.comap φ) hZ' d') (eq_of_scheme_sheaf_lem_107 Z aux_sym_5944 d)
          (eq_of_scheme_sheaf_lem_391 φ Z aux_sym_5944 hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length
            = d'.auxDef_203.length + 1 := AuxNs4672.eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
        have hn : n < d'.auxDef_203.length := by omega
        exact of_scheme_lem_30 (eq_of_scheme_sheaf_lem_151 φ Z aux_sym_5944 hZ' σ (n + 1) hi hn)
          (AuxNs4672.eq_of_scheme_sheaf_lem_212 (Z.comap φ) hZ' d' n)
          (AuxNs4672.eq_of_scheme_sheaf_lem_212 Z aux_sym_5944 d n)
          (eq_of_scheme_sheaf_lem_151 φ Z aux_sym_5944 hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact AuxNs4672.comap_eq_of_scheme_sheaf_lem_50
          (AuxNs4672.eq_of_sheaf_lem_31 (Z.comap φ) hZ' d')
          (AuxNs4672.eq_of_sheaf_lem_31 Z aux_sym_5944 d).symm φ Z (Z.comap φ) rfl
          ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center 0)
          ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center 0)
          (heq_of_eq (aux_eq_lem_579 Z aux_sym_5944 d))
          (heq_of_eq (aux_eq_lem_579 (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.length
            = d'.auxDef_203.length + 1 := AuxNs4672.eq_of_sheaf_lem_26 (Z.comap φ) hZ' d'
        have hn : n < d'.auxDef_203.length := by omega
        exact AuxNs4672.comap_eq_of_scheme_sheaf_lem_50
          (AuxNs4672.eq_of_sheaf_lem_36 (Z.comap φ) hZ' d' n)
          (AuxNs4672.eq_of_sheaf_lem_36 Z aux_sym_5944 d n).symm (σ n hn.le)
          (d.auxDef_203.center n) (d'.auxDef_203.center n) (aux_sym_4296 n hn)
          ((AuxStruct155.sheaf_aux (Z.comap φ) hZ' d').auxDef_203.center (n + 1))
          ((AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203.center (n + 1))
          (heq_of_eq (AuxNs4672.eq_of_scheme_sheaf_lem_258 Z aux_sym_5944 d n))
          (heq_of_eq (AuxNs4672.eq_of_scheme_sheaf_lem_258 (Z.comap φ) hZ' d' n))

end AuxNs6572

end
