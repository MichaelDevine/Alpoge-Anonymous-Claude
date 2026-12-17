import Mathlib
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeMod6
import Reductions.General.AuxLemmas4
import Reductions.Scheme.SchemeSheafAlgHomEq
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeMod9
import Reductions.Scheme.SchemeSheafIdeal2
import Reductions.Scheme.SchemeMvpolyMatrix
import Reductions.Scheme.SchemeSheafListDefs8
import Reductions.Scheme.SchemeMod4
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem aux_lem_18648 (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_139.{u} :=
  aux_lem_32558 aux_sym_4595 aux_lem_24357

theorem aux_lem_1610
    (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) (hS : schemeDef_139.{u}) :
    schemeDef_291 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) := by
  have h := of_scheme_lem_334 (auxDef_4747 A hw)
    (auxDef_13976 h_step_13798 h_step_27617 aux_sym_4595)
    (aux_lem_11864 A hAlg hw aux_sym_4595 hcmp)
    (aux_lem_9599 A hAlg hw)
    (aux_lem_17844 A hw) hS aux_sym_4595 aux_lem_14116
  rw [aux_eq_lem_3777,
    aux_lem_2314 A hw h_step_13798 h_step_27617 aux_sym_4595 hex] at h
  exact h

theorem aux_lem_18929
    (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) (hS : schemeDef_139.{u}) :
    schemeDef_118 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) := by
  have h := of_scheme_lem_93 (auxDef_4747 A hw)
    (auxDef_13976 h_step_13798 h_step_27617 aux_sym_4595)
    (aux_lem_11864 A hAlg hw aux_sym_4595 hcmp)
    (aux_lem_9599 A hAlg hw)
    (aux_lem_17844 A hw) hS aux_sym_4595 aux_lem_14116
  rw [aux_eq_lem_3777,
    aux_lem_2314 A hw h_step_13798 h_step_27617 aux_sym_4595 hex] at h
  exact h

theorem aux_lem_19927 (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) :
    schemeDef_291 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) :=
  aux_lem_1610 A hAlg hw h_step_13798 h_step_27617
    aux_sym_4595 hex hcmp (aux_lem_18648 aux_sym_4595)

theorem aux_lem_28451 (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) :
    schemeDef_118 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) :=
  aux_lem_18929 A hAlg hw h_step_13798 h_step_27617
    aux_sym_4595 hex hcmp (aux_lem_18648 aux_sym_4595)

theorem aux_lem_19082 (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) :
    schemeDef_259 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) := by
  have h := of_scheme_lem_45 (auxDef_4747 A hw)
    (auxDef_13976 h_step_13798 h_step_27617 aux_sym_4595)
    (aux_lem_11864 A hAlg hw aux_sym_4595 hcmp)
    (aux_lem_28433 A hAlg hw) aux_lem_14116
  rw [aux_eq_lem_3777,
    aux_lem_2314 A hw h_step_13798 h_step_27617 aux_sym_4595 hex] at h
  exact h

theorem of_scheme_lem_143 (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ aux_sym_9633 = aux_sym_1632) :
    AuxNs3978 u (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex k V aux_sym_1632)
      (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex k Y aux_sym_9633) := by
  have h := of_scheme_lem_172 (auxDef_4747 A hw)
    (auxDef_13976 h_step_13798 h_step_27617 aux_sym_4595)
    (aux_lem_11864 A hAlg hw aux_sym_4595 hcmp)
    (aux_lem_9599 A hAlg hw)
    (aux_lem_17844 A hw)
    (aux_lem_18648 aux_sym_4595) aux_sym_4595 aux_lem_14116
    k Y V aux_sym_9633 aux_sym_1632 u r hu
  rw [aux_eq_lem_3777] at h
  rw [← aux_lem_2314 A hw h_step_13798 h_step_27617 aux_sym_4595 hex,
    AuxNs6100.eq_of_scheme_lem_442, AuxNs6100.eq_of_scheme_lem_442]
  exact h

end AuxNs6572
