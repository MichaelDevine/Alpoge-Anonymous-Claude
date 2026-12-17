import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeSheafSubmoduleEq7
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafRingHom16
import Reductions.Scheme.SchemeMvpolyIdeal
import Reductions.Scheme.SchemeSheafFinsetSubset
import Reductions.Scheme.SchemeSheafListEq25
import Reductions.Scheme.SchemeMvpolyRingHom3
import Reductions.Scheme.SchemeSheafList29
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeContinuousIUnion
import Reductions.Scheme.SchemeSheafRingHomEq2
import Reductions.Scheme.SchemeRingHomCompact
import Reductions.General.AuxLemmas3
import Reductions.Scheme.SchemeMod15
import Reductions.Scheme.SchemeEq
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem of_scheme_lem_129 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    AuxNs491 k Y p (auxDef_10643 k Y p) := by
  have hiso : schemeDef_146 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 :=
    aux_lem_24931 auxDef_9400.{u}
      aux_lem_28337
  have h_step_35302 : schemeDef_141 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 :=
    aux_lem_29809 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091
  have h_step_5830 : schemeDef_39 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 aux_lem_26981 :=
    aux_lem_17223
  show AuxNs491 k Y p
    (auxDef_1544 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 aux_lem_26981 k Y p)
  exact scheme_lem_13 auxDef_9400.{u} aux_lem_10751
    aux_lem_16507 aux_lem_22091 aux_lem_26981
    (aux_lem_33107 auxDef_9400.{u}
      aux_lem_6582 aux_lem_10751 aux_lem_16507
      aux_lem_22091)
    h_step_35302
    (aux_lem_12529 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    h_step_5830
    (aux_lem_8267 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    (aux_lem_7425 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    (aux_lem_22157 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091 hiso h_step_35302
      aux_lem_26981 h_step_5830)
    (aux_lem_18841 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    (aux_lem_5365 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    (aux_lem_7665 auxDef_9400.{u} aux_lem_10751
      aux_lem_16507 aux_lem_22091)
    aux_lem_23847 aux_lem_32509 k Y p

theorem aux_lem_22110 :
    auxDef_3075.{u} :=
  of_scheme_lem_465 auxDef_9400.{u}
    aux_lem_10751 aux_lem_16507 aux_lem_22091
    aux_lem_6582
    aux_lem_26465
    aux_lem_26981
    aux_lem_11774
    of_scheme_lem_129

theorem aux_lem_15664 :
    schemeDef_152.{u} := by
  obtain ⟨R, hR, _, _⟩ := aux_lem_22110.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).auxDef_109, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end AuxNs6572
