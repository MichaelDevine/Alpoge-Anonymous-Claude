import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs4161

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_621 (s : AuxNs4161 p I m E) :
    s.toAuxStruct71.aux_sym_535 0 = s.toAuxStruct71.isoZero.hom := by
  have h0 : s.toAuxStruct71.aux_decl_44 (le_refl 0) = 𝟙 (s.toAuxStruct71.auxDef_136 0) := by
    rw [AuxStruct71.aux_eq_lem_11837]
    have aux_sym_8526 : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [aux_sym_8526, CategoryTheory.Functor.map_id]
  rw [AuxStruct71.aux_eq_lem_8889, h0, Category.id_comp]

theorem aux_lem_5189 (s : AuxNs4161 p I m E) (i : ℕ)
    (x : ↥(s.toAuxStruct71.auxDef_136 (i + 1))) :
    (s.toAuxStruct71.aux_sym_535 (i + 1)).base x =
      (s.toAuxStruct71.aux_sym_535 i).base ((s.toAuxStruct71.aux_sym_1013 i).base x) := by
  have h : s.toAuxStruct71.aux_sym_1013 i ≫ s.toAuxStruct71.aux_sym_535 i =
      s.toAuxStruct71.aux_sym_535 (i + 1) := by
    rw [s.toAuxStruct71.aux_eq_lem_9810 i]
    exact s.toAuxStruct71.aux_eq_lem_4611 (Nat.le_succ i)
  rw [← h]
  rfl

theorem aux_lem_6919 (s : AuxNs4161 p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toAuxStruct71.auxDef_136 (i + 1))) :
    (s.toAuxStruct71.aux_decl_44 (hj.trans (Nat.le_succ i))).base x =
      (s.toAuxStruct71.aux_decl_44 hj).base ((s.toAuxStruct71.aux_sym_1013 i).base x) := by
  have h : s.toAuxStruct71.aux_sym_1013 i ≫ s.toAuxStruct71.aux_decl_44 hj =
      s.toAuxStruct71.aux_decl_44 (hj.trans (Nat.le_succ i)) := by
    rw [s.toAuxStruct71.aux_eq_lem_9810 i]
    exact s.toAuxStruct71.aux_eq_lem_9867 hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem aux_eq_lem_52 (s : AuxNs4161 p I m E) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toAuxStruct71.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.fld_44 n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem comap_le_lem_7 (s : AuxNs4161 p I m E) (i : ℕ)
    (hi : i < s.toAuxStruct71.length) :
    (s.ideal i).comap (s.toAuxStruct71.aux_sym_1013 i) ≤ s.ideal (i + 1) := by
  rw [← s.fld_2193 i hi]
  exact fun U => Ideal.mul_le_right

theorem aux_subset_lem_13 (s : AuxNs4161 p I m E) (i : ℕ)
    (hi : i < s.toAuxStruct71.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toAuxStruct71.auxDef_136 (i + 1)))) ⊆
      ⇑(s.toAuxStruct71.aux_sym_1013 i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toAuxStruct71.auxDef_136 i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.comap_le_lem_7 i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem aux_subset_lem_66 (s : AuxNs4161 p I m E) (i : ℕ)
    (hi : i ≤ s.toAuxStruct71.length) :
    (((s.ideal i).support : Set ↥(s.toAuxStruct71.auxDef_136 i))) ⊆
      ⇑(s.toAuxStruct71.aux_sym_535 i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.aux_sym_3230, s.aux_eq_lem_621]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toAuxStruct71.length := Nat.lt_of_succ_le hi
    have h1 : (s.toAuxStruct71.aux_sym_1013 n).base x ∈
        ((s.ideal n).support : Set ↥(s.toAuxStruct71.auxDef_136 n)) :=
      s.aux_subset_lem_13 n hn hx
    have h2 : (s.toAuxStruct71.aux_sym_535 n).base ((s.toAuxStruct71.aux_sym_1013 n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toAuxStruct71.aux_sym_535 (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.aux_lem_5189 n x]
    exact h2

theorem aux_subset_lem_14 (s : AuxNs4161 p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toAuxStruct71.length) :
    (((s.toAuxStruct71.center i).support : Set ↥(s.toAuxStruct71.auxDef_136 i))) ⊆
      ⇑(s.toAuxStruct71.aux_sym_535 i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ aux_sym_2398 (s.ideal i) m := s.fld_1330 i hi hx
  have h2 : x ∈ aux_sym_2398 (s.ideal i) 1 :=
    subset_of_sheaf_lem_2 (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toAuxStruct71.auxDef_136 i)) :=
    (iff_of_sheaf_lem_5 (s.ideal i) x).mp h2
  exact s.aux_subset_lem_66 i (le_of_lt hi) h3

theorem aux_lem_17532 (s : AuxNs4161 p I m E) (hm : 1 ≤ m) :
    s.toAuxStruct71.auxDef_8758 ((I.support : Set ↥X)) := by
  intro i hi
  exact s.aux_subset_lem_14 hm i hi

end AuxNs4161

theorem AuxNs6492.AuxNs91.aux_lem_606 {T : AuxNs6492.{u}} (hV : T.AuxNs91) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hV.fld_2769
  have : AlgebraicGeometry.QuasiCompact T.aux_sym_535 := hV.fld_16
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact of_scheme_lem_429 T.aux_sym_535

end AuxNs6572
