import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

open Classical in
noncomputable def aux_decl_96 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem eq_of_scheme_sheaf_lem_369 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * aux_decl_96 A F m = A := by
  have hx : aux_decl_96 A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem comap_eq_of_scheme_sheaf_lem_166 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem eq_of_scheme_sheaf_lem_44 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    schemeSheafComapDef_21 (𝟙 X) Z = Z := by
  rw [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]

private def schemeSheafDef_6 {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => AuxNs4921 Z

private def schemeSheafDef_79 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, schemeSheafDef_6 Z (i + 1) ⟶ schemeSheafDef_6 Z i
  | 0 => AuxNs4921.proj Z
  | (_ + 1) => 𝟙 (AuxNs4921 Z)

private def schemeSheafDef_70 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (schemeSheafDef_6 Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def schemeSheafDef_11 {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, schemeSheafDef_6 Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => AuxNs4921.proj Z

private def schemeSheafComapDef_25 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (schemeSheafDef_6 Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m

private def schemeSheafListDef_22 {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (schemeSheafDef_6 Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (schemeSheafDef_9 (AuxNs4921.proj Z) Z) ++ [schemeSheafComapDef_21 (AuxNs4921.proj Z) Z]

private theorem of_scheme_sheaf_lem_196 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    AuxNs5124 (schemeSheafDef_79 Z i) (schemeSheafDef_70 Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AuxNs5124 (AuxNs4921.proj Z) Z
  exact AuxNs4921.of_scheme_sheaf_lem_57 Z

private def schemeSheafDef_65 {X : Scheme.{u}} (Z : X.IdealSheafData) : AuxStruct155 X where
  length := 1
  obj := schemeSheafDef_6 Z
  map := schemeSheafDef_79 Z
  isoZero := Iso.refl X
  center := schemeSheafDef_70 Z
  fld_1324 := fun i hi => of_scheme_sheaf_lem_196 Z i hi

private theorem eq_of_scheme_sheaf_lem_6 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    schemeSheafDef_11 Z (i + 1) = schemeSheafDef_79 Z i ≫ schemeSheafDef_11 Z i := by
  cases i with
  | zero =>
      show AuxNs4921.proj Z = AuxNs4921.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show AuxNs4921.proj Z = 𝟙 (AuxNs4921 Z) ≫ AuxNs4921.proj Z
      exact (Category.id_comp _).symm

private theorem lt_of_scheme_sheaf_lem {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (h_step_26621 : (Z.support : Set ↥X) ⊆ aux_sym_2398 I m) :
    ∀ i : ℕ, i < 1 →
      ((schemeSheafDef_70 Z i).support : Set ↥(schemeSheafDef_6 Z i)) ⊆ aux_sym_2398 (schemeSheafComapDef_25 I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ aux_sym_2398 (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact h_step_26621

private theorem lt_of_scheme_sheaf_lem_12 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((schemeSheafDef_70 Z i).subschemeι ≫ schemeSheafDef_11 Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact aux_sym_4595

private theorem lt_of_scheme_sheaf_lem_14 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z E) :
    ∀ i : ℕ, i < 1 →
      AuxNs3933 (schemeSheafDef_11 Z i ≫ p) (schemeSheafDef_70 Z i) (schemeSheafListDef_22 Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AuxNs3933 (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [comap_eq_of_scheme_sheaf_lem_166 E, Category.id_comp]
  exact h_step_52795

private theorem comap_lt_of_scheme_sheaf_lem {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (aux_sym_2075 : ∃ B : (AuxNs4921 Z).IdealSheafData,
      (Z.comap (AuxNs4921.proj Z)) ^ m * B = I.comap (AuxNs4921.proj Z)) :
    ∀ i : ℕ, i < 1 →
      schemeSheafComapDef_21 (schemeSheafDef_79 Z i) (schemeSheafDef_70 Z i) ^ m * schemeSheafComapDef_25 I Z m (i + 1) =
        (schemeSheafComapDef_25 I Z m i).comap (schemeSheafDef_79 Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show schemeSheafComapDef_21 (AuxNs4921.proj Z) Z ^ m *
      aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m =
    (I.comap (𝟙 X)).comap (AuxNs4921.proj Z)
  rw [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]
  exact eq_of_scheme_sheaf_lem_369 _ _ _ aux_sym_2075

private theorem lt_of_scheme_sheaf_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      schemeSheafListDef_22 Z E (i + 1) =
        (schemeSheafListDef_22 Z E i).map (schemeSheafDef_9 (schemeSheafDef_79 Z i) (schemeSheafDef_70 Z i)) ++
          [schemeSheafComapDef_21 (schemeSheafDef_79 Z i) (schemeSheafDef_70 Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (schemeSheafDef_9 (AuxNs4921.proj Z) Z) ++ [schemeSheafComapDef_21 (AuxNs4921.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (schemeSheafDef_9 (AuxNs4921.proj Z) Z) ++
        [schemeSheafComapDef_21 (AuxNs4921.proj Z) Z]
  rw [comap_eq_of_scheme_sheaf_lem_166 E]

namespace AuxNs3839

def schemeSheafListDef_10 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_step_52795 : AuxNs3933 p Z E)
    (h_step_26621 : (Z.support : Set ↥X) ⊆ aux_sym_2398 I m)
    (aux_sym_2075 : ∃ B : (AuxNs4921 Z).IdealSheafData,
      (Z.comap (AuxNs4921.proj Z)) ^ m * B = I.comap (AuxNs4921.proj Z)) :
    AuxNs3839 p I m E where
  toAuxStruct155 := schemeSheafDef_65 Z
  proj := schemeSheafDef_11 Z
  proj_zero := rfl
  aux_sym_4439 := fun i => eq_of_scheme_sheaf_lem_6 Z i
  ideal := schemeSheafComapDef_25 I Z m
  boundary := schemeSheafListDef_22 Z E
  aux_sym_3230 := rfl
  boundary_zero := rfl
  fld_1330 := lt_of_scheme_sheaf_lem I Z m h_step_26621
  aux_sym_4760 := lt_of_scheme_sheaf_lem_12 Z aux_sym_4595
  aux_sym_2162 := lt_of_scheme_sheaf_lem_14 Z E h_step_52795
  fld_2193 := comap_lt_of_scheme_sheaf_lem I Z m aux_sym_2075
  fld_44 := lt_of_scheme_sheaf_lem_2 Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (h_step_52795 : AuxNs3933 p Z E)
  (h_step_26621 : (Z.support : Set ↥X) ⊆ aux_sym_2398 I m)
  (aux_sym_2075 : ∃ B : (AuxNs4921 Z).IdealSheafData,
    (Z.comap (AuxNs4921.proj Z)) ^ m * B = I.comap (AuxNs4921.proj Z))

@[simp]
theorem aux_eq_lem_4502 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).toAuxStruct155.length = 1 := rfl

@[simp]
theorem aux_eq_lem_14627 (i : ℕ) :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).toAuxStruct155.obj (i + 1) = AuxNs4921 Z := rfl

theorem aux_eq_lem_6501 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).toAuxStruct155.obj 0 = X := rfl

theorem aux_eq_lem_709 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).toAuxStruct155.map 0 = AuxNs4921.proj Z := rfl

theorem aux_eq_lem_8204 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).proj 1 = AuxNs4921.proj Z := rfl

theorem aux_eq_lem_2582 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).toAuxStruct155.center 0 = Z := rfl

theorem comap_lem_47 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).ideal 1 =
      aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m := rfl

theorem aux_lem_16159 :
    (schemeSheafListDef_10 p I m E Z aux_sym_4595 h_step_52795 h_step_26621 aux_sym_2075).boundary 1 =
      E.map (schemeSheafDef_9 (AuxNs4921.proj Z) Z) ++ [schemeSheafComapDef_21 (AuxNs4921.proj Z) Z] := rfl

end AuxNs3839

end AuxNs6572
