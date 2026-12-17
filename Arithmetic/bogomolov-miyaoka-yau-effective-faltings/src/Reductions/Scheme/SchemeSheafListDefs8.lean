import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeEq2
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure SchemeStruct where
  aux_sym_10991 : schemeDef_290.{u}
  aux_sym_1070 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AuxNs3935 (aux_sym_10991 k Y p)
  scheme_fld_18 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (aux_sym_5181 : AuxNs2963 (Scheme.Hom.ker ((aux_sym_10991 k Y p).auxDef_6768 K)))
    (h_step_52795 : AuxNs918 (schemeDef_229 (aux_sym_10991 k Y p).aux_sym_4708 K) []),
    AuxNs3935 ((aux_sym_10991 k Y p).sheafListDef_12 K aux_sym_5181 h_step_52795)

theorem of_scheme_lem_45 (R : AuxNs6100.{u})
    (C : SchemeStruct.{u}) (hinv : R.schemeDef_288)
    (h_step_16375 : R.schemeDef_259)
    (h_step_52795 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → AuxNs918 q []) :
    schemeDef_259 (R.auxDef_6318 C.aux_sym_10991) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 p K) :=
    of_scheme_lem_296 p K
  have h_step_21445 : AlgebraicGeometry.QuasiCompact (schemeDef_229 p K) :=
    of_scheme_lem_413 p K
  have h_step_53589 : AuxNs918
      (schemeDef_229 (C.aux_sym_10991 k Y p).aux_sym_4708 K)
      ([] : List (aux_sym_125 (C.aux_sym_10991 k Y p).aux_sym_4708 K).IdealSheafData) :=
    h_step_52795 K (aux_sym_125 (C.aux_sym_10991 k Y p).aux_sym_4708 K)
      (schemeDef_229 (C.aux_sym_10991 k Y p).aux_sym_4708 K)
      (AuxNs5119.aux_lem_16871 (C.aux_sym_10991 k Y p) K)
  have hsq : IsPullback (schemeDef_148 p K) ((C.aux_sym_10991 k Y p).auxDef_6768 K)
      (C.aux_sym_10991 k Y p).emb (schemeDef_148 (C.aux_sym_10991 k Y p).aux_sym_4708 K) :=
    (AuxNs5119.aux_lem_17690 (C.aux_sym_10991 k Y p) K).flip
  have aux_sym_10493 : AlgebraicGeometry.Flat (schemeDef_148 (C.aux_sym_10991 k Y p).aux_sym_4708 K) :=
    inferInstance
  have h_step_10741 : AlgebraicGeometry.QuasiCompact (C.aux_sym_10991 k Y p).emb := inferInstance
  have h_step_51505 : AlgebraicGeometry.QuasiCompact ((C.aux_sym_10991 k Y p).auxDef_6768 K) :=
    of_scheme_lem_446 hsq
  have h_step_15849 : AuxNs2963 (Scheme.Hom.ker ((C.aux_sym_10991 k Y p).auxDef_6768 K)) := by
    rw [comap_eq_of_scheme_lem_39 hsq]
    exact AuxNs2963.comap_of_scheme_sheaf_lem_103 (C.aux_sym_10991 k Y p).fld_1829 _
  exact AuxNs1146.of_scheme_lem_298 (h_step_16375 k Y p (C.aux_sym_10991 k Y p) K h_step_15849 h_step_53589)
    (hinv K (aux_sym_125 p K) (schemeDef_229 p K)
      ((C.aux_sym_10991 k Y p).sheafListDef_12 K h_step_15849 h_step_53589)
      (C.aux_sym_10991 K (aux_sym_125 p K) (schemeDef_229 p K))
      (C.scheme_fld_18 k Y p K h_step_15849 h_step_53589)
      (C.aux_sym_1070 K (aux_sym_125 p K) (schemeDef_229 p K)))

def auxDef_13976 (h_step_13798 : schemeDef_284.{u})
    (h_step_27617 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    SchemeStruct.{u} where
  aux_sym_10991 := auxDef_3706 h_step_13798 h_step_27617 aux_sym_4595
  aux_sym_1070 := fun k _ _ Y p _ _ _ _ => schemeDef_254 h_step_13798 h_step_27617 aux_sym_4595 k Y p
  scheme_fld_18 := fun k _ _ Y p _ _ _ _ K _ _ _ aux_sym_5181 h_step_53589 =>
    schemeDef_11 h_step_13798 h_step_27617 aux_sym_4595 k K Y p aux_sym_5181 h_step_53589

@[simp]
theorem aux_eq_lem_3777 (h_step_13798 : schemeDef_284.{u})
    (h_step_27617 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    (auxDef_13976 h_step_13798 h_step_27617 aux_sym_4595).aux_sym_10991 = auxDef_3706 h_step_13798 h_step_27617 aux_sym_4595 :=
  rfl

end AuxNs6572

end
