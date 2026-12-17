module
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

namespace AuxNs3019.AuxNs5030

theorem aux_lem_10450 (h_step_20222 : polyCoeffDef_53)
    (hroots : polyPrimeDef_3) (hmid : polyPrimeEvalDef_5) (h_step_8435 : finsetDef_18)
    (hbounds : polyCoeffSumDef) (hsep : polyCoeffDef_17)
    (h_step_37040 : auxDef_7268) (h_step_1177 : auxDef_6708)
    (h_step_5316 : polyPrimeEvalDef_8) (htail : auxDef_371)
    (htop : auxDef_2596) : auxDef_5046 :=
  htop (h_step_1177 h_step_20222 hroots) h_step_5316 (htail h_step_20222 hmid h_step_8435 (h_step_37040 hbounds hsep))

theorem aux_lem_10119 (h_step_20222 : polyCoeffDef_53)
    (hroots : polyPrimeDef_3) (aux_sym_8976 : auxDef_5854) :
    polyPrimeCoeffDef_2 :=
  aux_sym_8976 h_step_20222 hroots

theorem aux_lem_27702 (h_step_54498 : auxDef_5046)
    (aux_sym_8976 : polyPrimeCoeffDef_2) (aux_sym_3898 : auxDef_5868) :
    auxDef_2001 :=
  aux_sym_3898 h_step_54498 aux_sym_8976

theorem aux_lem_24898 (h_step_54498 : auxDef_5046)
    (aux_sym_1515 : auxDef_3187) (hsq : auxDef_5058) :
    auxDef_1061 :=
  hsq h_step_54498 aux_sym_1515

theorem aux_lem_33194 (hsq : auxDef_1061)
    (aux_sym_3753 : auxDef_9416) : auxDef_10335 :=
  aux_sym_3753 hsq

end AuxNs3019.AuxNs5030
