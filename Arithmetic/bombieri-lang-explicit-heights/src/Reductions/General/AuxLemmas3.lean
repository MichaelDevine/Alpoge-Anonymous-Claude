import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafAlgHomEq
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeCompactExists
import Reductions.Scheme.SchemeSubmoduleIdeal
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafIUnion
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafComap3
import Reductions.Scheme.SchemeSheafComap11
import Reductions.Scheme.SchemeSheafFinset10
import Reductions.General.AuxDefs
import Reductions.Sheaf.SheafLe
import Reductions.General.AuxLemmas5
import Reductions.General.AuxLemmas
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafRingHomLe2
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeMvpolyIdeal
import Reductions.Scheme.SchemeMvpolyRingHom3
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeMod15

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem aux_lem_21910 :
    (auxDef_8794 aux_lem_32118.{u}).AuxStruct63 :=
  aux_lem_16715 aux_lem_32118

noncomputable abbrev auxDef_9400 : schemeSheafListDef_50.{u} :=
  auxDef_8286 aux_lem_32118 aux_lem_10754.{u}

theorem aux_lem_24931 (A : schemeSheafListDef_50.{u}) (h : schemeDef_48.{u} A) :
    schemeDef_146.{u} A aux_lem_10751
      aux_lem_16507 aux_lem_22091 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ i hi
  exact h k Y aux_sym_9633
    (schemeDef_202 aux_lem_10751 aux_lem_16507
      aux_lem_22091 k Y aux_sym_9633) i hi

theorem aux_lem_7630 :
    AuxNs2584.SchemeStruct8 AuxNs2584.schemeSheafDef_74.{u} auxDef_9400.{u} := by
  have h : AuxNs2584.schemeSheafDef_28.{u} = AuxNs2584.schemeSheafDef_74.{u} := by
    funext X T
    rw [AuxNs2584.scheme_sheaf_eq_lem_7]
    rfl
  have h2 := AuxNs2584.aux_lem_31048 auxDef_9400.{u}
  rwa [h] at h2

theorem aux_lem_28337 :
    schemeDef_48.{u} auxDef_9400.{u} :=
  AuxNs2584.aux_lem_20999 AuxNs2584.aux_lem_9348.{u}
    aux_lem_32118.{u} aux_lem_21910 aux_lem_10754.{u}
    aux_lem_7630.{u}

theorem aux_lem_26465 :
    schemeDef_197 auxDef_9400.{u} :=
  aux_lem_7470 auxDef_9400.{u}
    aux_lem_28337

theorem aux_lem_26981 :
    schemeDef_191 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 :=
  aux_lem_18625 auxDef_9400.{u} aux_lem_10751
    aux_lem_16507 aux_lem_22091
    (aux_lem_24931 auxDef_9400.{u}
      aux_lem_28337)
    (aux_lem_8789 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    aux_lem_32118

theorem aux_lem_6582 : AuxNs6718 auxDef_9400.{u} :=
  aux_lem_27862 aux_lem_32118 aux_lem_21910
    aux_lem_10754
    (aux_lem_25913 (auxDef_8794 aux_lem_32118) aux_lem_21910)

noncomputable def auxDef_10643 : AuxNs2866.{u} :=
  auxDef_1544 auxDef_9400.{u} aux_lem_10751
    aux_lem_16507 aux_lem_22091 aux_lem_26981

end AuxNs6572
