import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem of_scheme_lem_302 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_11013 := by
  intro i hi
  exact S.schemeSheafListDef_5.aux_sym_2162 i hi

private theorem le_of_scheme_lem_53 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    ∀ i, i ≤ S.aux_sym_272 → AlgebraicGeometry.Smooth (S.schemeDef_20 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.aux_sym_4708 := S.fld_165
      rw [AuxNs2614.aux_eq_lem_2948, AuxStruct71.aux_eq_lem_621]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.aux_sym_272 := hn
      have h_step_18671 : AlgebraicGeometry.Smooth (S.aux_sym_5623.aux_sym_535 n ≫ S.aux_sym_4708) :=
        ih (Nat.le_of_lt hlt)
      have h_step_25909 : AuxNs3933 (S.aux_sym_5623.aux_sym_535 n ≫ S.aux_sym_4708) (S.aux_sym_5623.center n)
          (S.schemeSheafListDef_5.boundary n) := S.schemeSheafListDef_5.aux_sym_2162 n hlt
      have hb : AuxNs5124 (S.aux_sym_5623.aux_sym_1013 n) (S.aux_sym_5623.center n) :=
        S.aux_sym_5623.aux_lem_28122 n hlt
      have hres := aux_lem_11688 h_step_25909 hb
      rw [AuxNs2614.aux_eq_lem_2948, AuxStruct71.aux_eq_lem_14680, Category.assoc]
      exact hres

private theorem of_scheme_lem_340 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_14250 := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.schemeDef_20 0) :=
        le_of_scheme_lem_53 S 0 (Nat.zero_le _)
      have h0 : S.auxDef_20 0 = ([] : List (S.aux_sym_217 0).IdealSheafData) := by
        rw [AuxNs2614.aux_eq_lem_11821, AuxNs1599.boundary_zero]
        rfl
      rw [h0]
      exact sheaf_list_of_scheme_lem (S.schemeDef_20 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.aux_sym_272 := hn
      have : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (n + 1)) :=
        of_scheme_lem_173 S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (n + 1)) := inferInstance
      have hE : AuxNs918 (S.aux_sym_5623.aux_sym_535 n ≫ S.aux_sym_4708)
          (S.schemeSheafListDef_5.boundary n) := ih (Nat.le_of_lt hlt)
      have h_step_25909 : AuxNs3933 (S.aux_sym_5623.aux_sym_535 n ≫ S.aux_sym_4708) (S.aux_sym_5623.center n)
          (S.schemeSheafListDef_5.boundary n) := S.schemeSheafListDef_5.aux_sym_2162 n hlt
      have hb : AuxNs5124 (S.aux_sym_5623.aux_sym_1013 n) (S.aux_sym_5623.center n) :=
        S.aux_sym_5623.aux_lem_28122 n hlt
      have hres := of_scheme_sheaf_lem_56
        (S.aux_sym_5623.aux_sym_535 n ≫ S.aux_sym_4708) (S.aux_sym_5623.aux_sym_1013 n)
        (S.aux_sym_5623.center n) (S.schemeSheafListDef_5.boundary n) hb hE h_step_25909
      rw [AuxNs2614.aux_eq_lem_2948, AuxStruct71.aux_eq_lem_14680, Category.assoc,
        AuxNs2614.aux_eq_lem_11821, S.schemeSheafListDef_5.fld_44 n hlt]
      exact hres

theorem aux_lem_18841 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_251 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact of_scheme_lem_302 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)

theorem aux_lem_5365 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_120 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact le_of_scheme_lem_53 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)

theorem aux_lem_7665 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_230 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact of_scheme_lem_340 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)

end AuxNs6572

end
