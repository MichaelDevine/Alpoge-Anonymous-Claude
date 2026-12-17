import Proofs.Computability.ComputableFinsetSumLe2
import Proofs.NumberField.NumberFieldMod

namespace aux_sym_5167.aux_sym_6953.AuxNs2846

open aux_sym_5167.AuxNs2305.AuxNs3864 aux_sym_5167.aux_sym_6953.AuxNs6654

theorem aux_le_lem_3061 {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    auxDef_977 g n ≤ auxDef_13551 r (g + n) :=
  (aux_le_lem_9979 g n).trans (ack_mono_left _ hr)

theorem aux_le_lem_1384 {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    auxDef_1289 g n M d ≤ auxDef_13551 r (g + n + M + d) :=
  (aux_le_lem_7645 g n M d).trans (ack_mono_left _ hr)

end aux_sym_5167.aux_sym_6953.AuxNs2846
