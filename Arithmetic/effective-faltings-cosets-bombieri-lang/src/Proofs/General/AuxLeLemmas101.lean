import Proofs.General.AuxLeLemmas106
import Proofs.General.AuxLeLemmas97
import Proofs.General.AuxLeLemmas109
import Proofs.General.AuxLeLemmas111
import Proofs.General.AuxLeLemmas96
import Proofs.General.AuxLeLemmas113
import Proofs.General.AuxEqLemmas30
import Proofs.NumberField.NumberFieldCoeffLe
import Proofs.General.CardLe10
import Proofs.General.AuxLeLemmas98
import Proofs.General.AuxLemmas1165
import Proofs.General.AuxLemmas1153
import Proofs.General.AuxLtLemmas14

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

theorem aux_le_lem_6429 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    auxDef_7021 auxDef_4765 E.aux_sym_9577 aux_sym_10515 (AuxNs306.auxDef_10092 q) (AuxNs306.auxDef_9730 q) (AuxNs306.auxDef_9187 q) d q t ≤
      aux_sym_4157.aux_sym_8097 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  aux_le_lem_1966 aux_lem_30781 aux_lem_1991 aux_lem_25022 aux_lem_10844 aux_lem_12816 hq d t

theorem aux_lem_21146 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (aux_sym_4157.aux_sym_8097 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  aux_lem_2027 aux_lem_30781 aux_lem_1991 aux_lem_25022 aux_lem_10844 aux_lem_12816 aux_lem_26055 hq d t (AuxNs306.aux_lem_14389 hq d t)

theorem aux_lem_27359 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (aux_sym_4157.aux_sym_8097 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  aux_lem_26140 aux_lem_30781 aux_lem_1991 aux_lem_25022 aux_lem_12816 aux_lem_26055 aux_lem_18805 aux_lem_11102 aux_lem_32646
    (AuxStruct14.aux_lem_19994 aux_sym_10514.AuxNs302.aux_lem_8603 AuxStruct14.aux_lem_7571 AuxStruct14.aux_decl_864) hq d t

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
