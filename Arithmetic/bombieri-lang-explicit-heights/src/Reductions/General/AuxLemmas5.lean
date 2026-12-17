import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafFinsetEq6

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem aux_lem_30184 : schemeSheafDef_62.{u} := by
  repeat intro _
  rename_i h
  exact of_scheme_sheaf_lem_34 h

def auxDef_8794 (hres : AuxNs5746.{u}) : AuxNs4980.{u} where
  fld_2230 := fun T alg j =>
    aux_sym_694.aux_sym_302 hres aux_lem_30184 T alg j
  fld_2703 := fun T rc => auxDef_7918 aux_lem_5082 T rc
  fld_636 := fun T rc => AuxNs2495.aux_sym_278 aux_lem_5082 T rc

def auxDef_8286 (hres : AuxNs5746.{u})
    (h_step_3470 : schemeSheafDef_57.{u}) : schemeSheafListDef_50.{u} :=
  (auxDef_8794 hres).auxDef_1893 h_step_3470

theorem aux_lem_27862 (hres : AuxNs5746.{u})
    (hB : (auxDef_8794 hres).AuxStruct63) (h_step_3470 : schemeSheafDef_57.{u})
    (h_step_13798 : schemeSheafListDef_38.{u} (auxDef_8794 hres)) :
    AuxNs6718 (auxDef_8286 hres h_step_3470) :=
  AuxNs4980.aux_lem_21167 (auxDef_8794 hres) hB h_step_3470 h_step_13798

end AuxNs6572

end
