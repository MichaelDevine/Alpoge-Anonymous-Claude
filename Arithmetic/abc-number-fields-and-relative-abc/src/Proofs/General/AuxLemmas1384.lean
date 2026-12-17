import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.NumberField.NumberFieldPlacePolyMem3
import Proofs.General.AuxLemmas1395
import Proofs.General.AuxLemmas1389
import Proofs.General.AuxLemmas1380
import Proofs.General.AuxLemmas1379
import Proofs.NumberField.NumberFieldMvpolySubmoduleMem5
import Proofs.General.AuxLemmas1398
import Proofs.NumberField.NumberFieldMvpolyFinrank130
import Proofs.NumberField.NumberFieldPlaceMvpoly140

namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_5167.aux_sym_10058

theorem aux_lem_13367 : auxDef_2801 :=
  fun _ _ hn hb => AuxNs21.aux_lem_32817 (fun F _ _ T s m J hyp one aux_sym_5952 =>
  AuxNs4887.aux_sym_388.aux_lem_1086 (aux_lem_16742 (G.aux_sym_1987.elim aux_nonempty_lem_94))
      AuxNs4887.aux_sym_388.aux_lem_18198
    AuxNs263.aux_lem_28236
    (aux_lem_9910 aux_lem_12615 aux_lem_23403) aux_sym_8425 aux_lem_21790
        (aux_lem_28008 AuxNs4129.aux_lem_17218)
    AuxNs4887.aux_sym_388.aux_sym_6199 AuxNs4887.aux_sym_388.aux_sym_7389 F T s m J hyp one
        (by rwa [AuxNs4887.aux_sym_388.numberFieldFinrankLogDef_71, add_comm])) hn hb

end aux_sym_5167.AuxNs108
