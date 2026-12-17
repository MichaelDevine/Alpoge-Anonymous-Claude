import Mathlib
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_242 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → AuxNs918 q []

theorem aux_lem_14116 : schemeDef_242.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact sheaf_list_of_scheme_lem q

theorem aux_lem_17844 (A : schemeSheafListDef_50.{u}) (h : schemeDef_197 A) :
    (auxDef_4747 A h).schemeDef_70 := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.auxDef_5775 A).auxDef_5174 (h k Y p D)).aux_decl_619.length := hi
  exact AuxStruct71.aux_ne_lem_157 _ hi'

theorem aux_lem_2314 (A : schemeSheafListDef_50.{u}) (h : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hw : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595) :
    (auxDef_4747 A h).auxDef_6318 (auxDef_3706 h_step_13798 h_step_52795 aux_sym_4595) =
      auxDef_1544 A h_step_13798 h_step_52795 aux_sym_4595 hw := by
  funext k _ _ Y p _ _ _ _
  rw [AuxNs6100.eq_of_scheme_lem_442, eq_of_scheme_lem_251]
  exact of_scheme_lem_419 A h h_step_13798 h_step_52795 aux_sym_4595 hw k Y p

end AuxNs6572

end
