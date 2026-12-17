module

public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs5859

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

variable (A : aux_sym_279) {Γ Δ : Type}

theorem dist_le_lem_32 {U : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) ⊞₂ aux_sym_9505 A.toAuxStruct53 V) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) ^ 2 ≤
      2 * aux_sym_6129 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) (aux_sym_9505 A.toAuxStruct53 V) - 2 * aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have h_step_48163 : Loc (aux_sym_352 U V) := AuxNs325.aux_sym_9630 hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := aux_sym_9780 (W := A.toAuxStruct53) hUV
  have h_step_43576 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) ^ 2 = H U + H V := by
    rw [hP, aux_eq_lem_15214, aux_eq_lem_12804 hU, aux_eq_lem_12804 hV, hP0]; ring
  have h_step_36880 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 U) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) = H U := by
    rw [aux_sym_876]; exact aux_eq_lem_981 h_step_48163 (aux_sym_10186 _ _)
  have h_step_9001 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 V) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) = H V := by
    rw [aux_sym_876]; exact aux_eq_lem_981 h_step_48163 (aux_sym_2975 _ _)
  have e1 := dist_lem ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) ⊞₂ aux_sym_9505 A.toAuxStruct53 V)
    (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have e2 := aux_eq_lem_15214 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) (aux_sym_9505 A.toAuxStruct53 V)
  have aux_sym_7858 := aux_eq_lem_15214 f (aux_sym_9505 A.toAuxStruct53 U)
  have aux_sym_755 := aux_eq_lem_15214 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have aux_sym_8197 := aux_eq_lem_12804 (W := A.toAuxStruct53) hU
  have h_step_33036 := aux_eq_lem_12804 (W := A.toAuxStruct53) hV
  have aux_sym_7635 := aux_lem_27896 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) (aux_sym_9505 A.toAuxStruct53 V)
  have aux_sym_4725 := aux_lem_27896 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) f (aux_sym_9505 A.toAuxStruct53 U)
  have aux_sym_5959 := aux_lem_27896 (aux_sym_9505 A.toAuxStruct53 U) f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have aux_sym_6145 := aux_lem_27896 (aux_sym_9505 A.toAuxStruct53 V) f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have aux_sym_8537 := aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_5545 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have c1 := aux_sym_876 ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) ⊞₂ aux_sym_9505 A.toAuxStruct53 V) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  have c2 := aux_sym_876 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) f
  have aux_sym_10146 := aux_sym_876 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) (aux_sym_9505 A.toAuxStruct53 U)
  have aux_sym_10046 := aux_sym_876 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) (aux_sym_9505 A.toAuxStruct53 V)
  have aux_sym_4544 := aux_sym_876 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 U) (aux_sym_9505 A.toAuxStruct53 V)
  have aux_sym_6327 := aux_sym_876 f (aux_sym_9505 A.toAuxStruct53 U)
  have aux_sym_6317 := aux_sym_876 f (aux_sym_9505 A.toAuxStruct53 V)
  have aux_sym_4986 := aux_sym_876 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V))
  nlinarith

end aux_sym_10207.AuxNs204.AuxNs5859
