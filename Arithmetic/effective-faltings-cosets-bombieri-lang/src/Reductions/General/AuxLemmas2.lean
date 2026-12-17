import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafFinsetDefs
import Reductions.Scheme.SchemeSheafFinsetDefs4
import Reductions.Scheme.SchemeSheafFinsetDefs3
import Reductions.Scheme.SchemeSheafComapLe9
import Reductions.Scheme.SchemeSheafContinuousSubset
import Reductions.Scheme.SchemeSheafFinsetEq
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem AuxNs4871.aux_lem_27399 : AuxNs4871.AuxStruct276.{u} where
  fld_1489 := scheme_finset_eq_lem_3
  fld_621 := scheme_sheaf_eq_lem_9

theorem aux_lem_33006 : AuxNs4678.{u} :=
  aux_lem_30522
    (AuxNs5955.aux_lem_16230
      (SchemeSheafNs4.aux_lem_28630
        (AuxNs4871.aux_lem_24989
          AuxNs4871.aux_lem_27399)))

theorem aux_le_lem_6848
    (hres : AuxNs5746.{u})
    (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  AuxNs4871.aux_le_lem_2713
    AuxNs4871.aux_lem_27399 hres n A B hspec

end AuxNs6572

end
