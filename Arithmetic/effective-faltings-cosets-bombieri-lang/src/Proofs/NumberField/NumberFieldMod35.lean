import Proofs.NumberField.NumberFieldFinrankLog32
import Proofs.NumberField.NumberFieldFinrankComputable4

namespace aux_sym_5167.AuxNs2305.NumberFieldNs2

open AuxNs3019 AuxNs3019.AuxNs1893 NumberField Module NumberFieldFinrankNs2

def auxDef_11829 : ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_13606 auxDef_5491 auxDef_8750 AuxNs2861.auxDef_9218

def auxDef_12372 : ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_9369 auxDef_5491 auxDef_8750 AuxNs2861.sharpConstant_2

def auxDef_8951 (e H d n : ℕ) : ℕ := auxDef_11829 e H d n + auxDef_11287 e H n

theorem aux_lem_14820 : AuxNs701 (auxDef_8733 auxDef_11829) :=
  aux_lem_6465 aux_sym_215

theorem aux_lem_5277 :
    AuxNs5248 (auxDef_8733 fun e H _ n => auxDef_921 1 1 e H n) :=
  aux_lem_23956 (by simpa only [finrank_self, Rat.numberField_discr, Int.natAbs_one] using finrank_of_number_field_lem_6 ℚ)

theorem aux_lem_12997 : AuxNs2490 (auxDef_10037 auxDef_12372 2) :=
  aux_lem_11685 aux_lem_16490

theorem aux_lem_11348 : AuxNs5176 (auxDef_10037 auxDef_12372) :=
  aux_lem_20385 aux_lem_16490

theorem aux_lem_23207 : AuxNs2961 (auxDef_10037 auxDef_12372) :=
  aux_lem_28263 aux_lem_16490

theorem aux_lem_23648 : AuxNs5601 (auxDef_10037 auxDef_12372) :=
  aux_lem_24036 aux_lem_16490

theorem aux_lem_3541 : AuxNs1234 (auxDef_10037 auxDef_12372 3) :=
  aux_lem_25753 aux_lem_16490

theorem aux_lem_10956 :
    AuxNs2116 (aux_sym_10775 fun e H _ n => auxDef_11287 e H n) ∧
      AuxNs1776 (aux_sym_10775 fun e H _ n => auxDef_11287 e H n) :=
  aux_lem_19210 aux_lem_27714

theorem aux_lem_3657 : AuxNs2573 (aux_sym_10775 auxDef_11829) :=
  aux_lem_10658 aux_sym_215

theorem aux_lem_16142 :
    AuxNs5266 (aux_sym_10775 auxDef_8951) ∧ AuxNs3415 (aux_sym_10775 auxDef_8951) ∧
      AuxNs5092 (aux_sym_10775 auxDef_8951) ∧ AuxNs4697 (aux_sym_10775 auxDef_8951) :=
  aux_lem_12779 aux_sym_215 aux_lem_27714

theorem aux_lem_3223 : AuxNs1816 fun r => (r + 1) * (auxDef_10037 auxDef_12372 r + 1) :=
  aux_lem_27071 aux_lem_16490

theorem aux_lem_28172 : AuxNs5214 (aux_sym_10775 auxDef_8951) :=
  aux_lem_20943 aux_sym_215 aux_lem_27714

end aux_sym_5167.AuxNs2305.NumberFieldNs2
