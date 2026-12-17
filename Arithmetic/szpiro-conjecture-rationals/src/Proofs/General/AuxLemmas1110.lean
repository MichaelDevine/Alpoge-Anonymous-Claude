import Proofs.General.AuxLemmas1142
import Proofs.NumberField.NumberFieldMvpolyMatrix100

namespace aux_sym_5167

open V V.aux_sym_6479 V.aux_sym_6479.aux_sym_340 V.aux_sym_6479.AuxNs370 in
theorem V.aux_lem_28494 (d : ℕ) : numberFieldFinrankFinsetDef_17 {d} fun C L => L + C :=
  AuxNs2192 aux_lem_12.1 aux_sym_2805 AuxNs296.aux_sym_8184 AuxNs296.aux_lem_18472 AuxNs296.aux_lem_24686
    (aux_lem_32109 aux_lem_12.1 aux_sym_2805 (aux_lem_747 aux_sym_2805) (aux_lem_6424 aux_sym_9712 aux_sym_2805)
      (aux_lem_13890 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 aux_lem_12.2.1)
      (aux_lem_2121 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 aux_lem_8713 AuxNs5957.aux_lem_609
        AuxNs296.aux_lem_28174) (aux_lem_22697 AuxNs289.aux_lem_14318.2)
      (aux_lem_27504 aux_sym_2805 AuxNs5957.aux_lem_4631 (aux_sym_66.aux_sym_8802 aux_lem_12.2.1)
        (aux_sym_6479.aux_lem_3828 (V.aux_decl_172.mono (Set.subset_univ _))))
      (aux_sym_5680 aux_decl_551 aux_lem_33396)) d

theorem aux_lem_32330 : AuxNs2565.AuxNs3104 := fun d => V.AuxNs3104.aux_exists_lem_417 (V.aux_lem_28494 d)

end aux_sym_5167
