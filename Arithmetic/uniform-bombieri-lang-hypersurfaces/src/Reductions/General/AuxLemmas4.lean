import Mathlib
import Reductions.Scheme.SchemeSheafIdeal10
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafMvpoly
import Reductions.Scheme.SchemeSheafList24
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem aux_lem_8003 : schemeDef_45.{u} := by
  intro k _ X X' q _ τ _ c h
  exact of_scheme_finset_lem_4 q τ c h

theorem aux_lem_15466 (aux_sym_4595 : auxDef_9415.{u}) :
    auxDef_11268.{u} := by
  intro k _ n m
  exact ⟨aux_lem_11645 aux_sym_4595 k n m, aux_lem_25223 aux_sym_4595 k n m⟩

theorem aux_lem_11864 (aux_sym_9507 : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 aux_sym_9507) (hw : schemeDef_197 aux_sym_9507) (aux_sym_4595 : auxDef_9415.{u})
    (hcmp : schemeDef_123.{u}) :
    (auxDef_4747 aux_sym_9507 hw).schemeDef_288 :=
  aux_lem_2301 aux_sym_9507 hAlg hw aux_sym_4595 hcmp
    aux_lem_8003 (aux_lem_15466 aux_sym_4595)

end AuxNs6572

end
