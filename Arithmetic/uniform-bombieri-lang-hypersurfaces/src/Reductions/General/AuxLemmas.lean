import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListDefs6
import Reductions.Sheaf.SheafLe
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.General.AuxLemmas2
import Reductions.Scheme.SchemeSheafComap16
import Reductions.Scheme.SchemeSheafRingHom4
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem aux_lem_29774
    (hres : AuxNs5746.{u})
    (aux_sym_2075 : aux_sym_694.AuxNs5909 hres)
    (hG : AuxNs4678.{u}) :
    (auxDef_8794 hres).AuxStruct63 where
  fld_2333 := aux_le_lem_10046 hres aux_sym_2075
  fld_1636 := aux_le_lem_6687 hres aux_sym_2075
  fld_2130 := fun n A L hspec =>
    SchemeSheafNs7.aux_le_lem_2713 hG hres n A L hspec
  fld_2882 := SchemeSheafNs14.aux_le_lem_4181 hres

theorem aux_lem_16715
    (hres : AuxNs5746.{u}) :
    (auxDef_8794 hres).AuxStruct63 :=
  aux_lem_29774 hres
    (aux_lem_9757 hres)
    aux_lem_33006.{u}

end AuxNs6572
