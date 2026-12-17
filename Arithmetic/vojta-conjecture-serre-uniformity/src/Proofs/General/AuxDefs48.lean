import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.General.AuxLemmas821
import Proofs.Scheme.SchemeIdealLocalRing4
import Proofs.Scheme.SchemeSheafSubmoduleMem
import Proofs.NumberField.NumberFieldFinrankLog26
import Proofs.Scheme.SchemeSheafValuationNeZero
import Proofs.Sheaf.SheafAlgHomNorm
import Proofs.Sheaf.SheafNumberFieldNormLe

namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4368 aux_sym_5167.AuxNs5494

structure AuxNs5867 : Prop where
  frames : AuxNs5494.AuxNs5867
  fld_1944 : AuxNs5098
  fld_605 : AuxNs514
  fld_2586 : AuxNs6695
  fld_1495 : AuxNs4814
  fld_2888 : AuxNs2971
  fld_2753 : AuxNs4951

theorem aux_lem_21642 (p : AuxNs5867) : logDef_44 :=
  have k := aux_lem_13822
  p.fld_2586 k.aux_sym_7738 k.dual aux_sym_6476.reg aux_sym_4338 (k.aux_sym_5544 aux_sym_6843) aux_lem_293.regular p.frames.aux_sym_9085
    (aux_sym_4431 k.aux_sym_7738 aux_sym_6476.reg aux_lem_293.transfer) (aux_sym_10404 k.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.linear aux_lem_293.transfer)
    (aux_sym_1887 k.aux_sym_7738 aux_lem_22141.aux_sym_7066 aux_lem_22141.bounded aux_lem_22141.root aux_sym_6476.reg aux_sym_6476.dependent aux_lem_293.transfer)
    (p.fld_1944 (aux_lem_3532 aux_lem_19335 aux_lem_21100 aux_lem_2308 aux_lem_293.base)
      aux_lem_293.sizes (aux_lem_25860 aux_lem_293 p.frames) fun g => aux_lem_20736 aux_lem_293 p.frames (g + 1))
    (p.fld_605 k.aux_sym_7738 aux_sym_6476.reg aux_lem_293.transfer)

theorem aux_lem_13400 (p : AuxNs5867) : AuxNs2703.auxDef_2893 ∧ auxDef_7810 auxDef_14213 := by
  have h := aux_lem_21642 p _ _ aux_lem_31955
  beta_reduce at h
  exact (p.fld_2888 (p.fld_1495 aux_lem_293.aux_sym_6031)).1 h

theorem aux_lem_8423 (p : AuxNs5867) : sheafNumberFieldFinrankDef_6 ∧ sheafNumberFieldFinrankDef_4 ∧ (logDef_63 → sheafNumberFieldFinrankDef_3) :=
  have atlas := aux_lem_30751 aux_lem_31357 aux_lem_5717 aux_lem_1298
    (aux_lem_17030 aux_lem_1298)
  have poly := aux_lem_24193 aux_lem_18416
  have aux_sym_7269 := aux_lem_12052 (aux_lem_28726 aux_lem_22910 aux_lem_27986) atlas aux_lem_13822.dual
    aux_lem_29158
  have divisor := AuxNs416.aux_lem_10340 aux_lem_18416 poly aux_lem_31337
  have ideal := AuxNs4368.aux_lem_10340 aux_lem_18416 poly aux_lem_31337
  have bounded := (aux_lem_1712 aux_lem_18416 atlas aux_sym_7269 aux_lem_13822.dual aux_lem_21100
    aux_lem_2308 poly divisor aux_lem_10486 aux_lem_28742 ideal _ aux_lem_10129.2 _).1
    (aux_lem_13400 p).2
  ⟨bounded, aux_lem_5144 aux_lem_18416 aux_lem_5717 bounded,
    p.fld_2753 aux_lem_18416 atlas aux_sym_7269 aux_lem_13822.dual aux_lem_21100 aux_lem_2308 poly divisor
      aux_lem_10486 aux_lem_28742 ideal _ aux_lem_10129.2⟩

end aux_sym_5167.AuxNs2703
