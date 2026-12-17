import Proofs.General.AuxLemmas239
import Proofs.NumberField.NumberFieldMvpolyMatrixLe40
import Proofs.NumberField.NumberFieldFinrankLogLe20
import Proofs.General.AuxLemmas117

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
open aux_sym_4157 (aux_sym_8097)

theorem aux_lem_27572 : auxDef_5019 :=
  have k := aux_lem_13822
  have transfer := aux_sym_3279 k.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.aux_sym_4716
  aux_sym_5323 k.aux_sym_7738 k.dual aux_sym_6476.reg aux_sym_4338 (k.aux_sym_5544 aux_sym_6843)
    (aux_sym_8882 aux_sym_6476.reg aux_sym_6476.dependent) aux_sym_9085 (aux_sym_8138 aux_sym_6476.reg aux_sym_6476.linear)
    (aux_sym_4431 k.aux_sym_7738 aux_sym_6476.reg transfer) (aux_sym_10404 k.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.linear transfer)
    (aux_sym_1887 k.aux_sym_7738 aux_lem_22141.aux_sym_7066 aux_lem_22141.bounded aux_lem_22141.root aux_sym_6476.reg aux_sym_6476.dependent transfer)
    (aux_sym_7088 k.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.linear aux_sym_6476.dependent)

theorem aux_lem_17569 : logDef_111 := by
  have root : aux_sym_7037.AuxNs5666.AuxNs1919 (AuxNs391.aux_sym_6031 0)^[9] := aux_lem_22141.root 0 _ _ ⟨(aux_lem_22141.aux_sym_7066 0).1, fun _ => le_rfl⟩
  have frames := AuxNs395.aux_lem_10243
  unfold AuxNs395.auxDef_12403 at frames
  have h := aux_lem_27572 _ _ (log_lem_48 aux_lem_22141.bounded root frames)
  beta_reduce at h
  unfold logDef_111 auxDef_10831
  exact log_lem_50 (X := fun g j => aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] g (auxDef_6723 g j) + 1) ^ 5))
    (Z := fun g _ => aux_sym_8097 3 (aux_sym_4185 g 3)) (T := fun g _ => aux_sym_8097 4 (aux_sym_4185 g 4)) h

theorem aux_lem_10919 : numberFieldFinrankLogDef_45 :=
  have atlas := aux_lem_30751 aux_lem_31357 aux_lem_5717 aux_lem_1298
    (aux_lem_17030 aux_lem_1298)
  have poly := aux_lem_24193 aux_lem_18416
  of_log_lem_41 aux_lem_18416 atlas
    (aux_lem_12052 (aux_lem_28726 aux_lem_22910 aux_lem_27986) atlas aux_lem_13822.dual
      aux_lem_29158) aux_lem_13822.dual aux_lem_21100 aux_lem_2308 poly
    (aux_lem_10340 aux_lem_18416 poly aux_lem_31337) aux_lem_10486 aux_lem_10129.2
    (c := fun g => auxDef_10831 g g) aux_lem_17569.aux_sym_4679

theorem aux_lem_20814 : numberFieldFinrankLogDef_97 :=
  aux_lem_962 (aux_lem_27517 aux_lem_18416) aux_lem_10486
    (aux_lem_15174 aux_lem_18416) aux_lem_10919

end aux_sym_5167.V.AuxNs1303
