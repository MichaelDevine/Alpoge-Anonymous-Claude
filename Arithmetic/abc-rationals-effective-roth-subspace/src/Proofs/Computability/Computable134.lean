import Proofs.Computability.Computable136
import Proofs.General.AuxLemmas1334
import Proofs.MvPolynomial.MvpolyPolyMatrix142

namespace aux_sym_4781.aux_sym_2335.AuxStruct14

theorem computable_lem_373 : Computable₂ fiveExponentialsConstantInternal :=
  ((computable_lem_593 5).comp (Primrec.nat_mul.comp
    (AuxNs239.computable_lem_48.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (AuxNs239.computable_lem_48.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (AuxNs239.computable_lem_48.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem aux_lem_24901 (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) :
    aux_sym_2335.AllCountsWithInternal auxDef_5311 :=
  aux_lem_4125 AuxNs508.aux_lem_3500 aux_sym_2624

theorem aux_lem_17878 (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) : CountsFiveExponentials2 :=
  aux_lem_3717 (aux_sym_6007 AuxNs508.aux_lem_3500) aux_sym_7389 aux_sym_2624

end aux_sym_4781.aux_sym_2335.AuxStruct14
