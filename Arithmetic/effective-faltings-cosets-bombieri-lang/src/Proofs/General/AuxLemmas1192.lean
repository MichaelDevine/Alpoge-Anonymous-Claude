import Proofs.General.AuxLemmas881
import Proofs.General.AuxLeLemmas80

namespace AuxNs4536

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294

theorem offCosetsWith_ack : OffCosetsWithInternal (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  aux_lem_28955 aux_lem_7870 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) _ _ (aux_sym_5167.IteratedHeightBounds.aux_lem_18487 4 17)
    (aux_lem_13251 _ _ (aux_sym_9103 1 4) (aux_lem_23943 _ _ (aux_lem_22510 1))) aux_lem_10153

end AuxNs4536

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

theorem cosetListWith_ack : CosetListWithInternal (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  aux_lem_16448 _ _ _ (aux_sym_9103 4 5) (aux_sym_5167.IteratedHeightBounds.aux_lem_18487 5 18) (aux_sym_6476 4) (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4))
    (aux_lem_7576 aux_sym_1024 _ _ (aux_sym_9103 1 4).1 (aux_lem_14081 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)))
    (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_21578 aux_lem_10315 aux_lem_20777 _ _ (aux_sym_9103 2 4) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2)))
    (aux_lem_9530 4 (by norm_num)) (aux_lem_15431 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)) (aux_lem_23161 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))

end aux_sym_5167.AuxNs2305.AuxNs3294
