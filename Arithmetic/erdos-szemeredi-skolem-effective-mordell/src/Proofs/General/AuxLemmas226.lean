module
public import Proofs.General.AuxLemmas138
public import Proofs.MvPolynomial.MvpolyMatrixIdeal18

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_16062 (hA : matrixDetComplexDef_61) (hM : matrixDetSumDef_9)
    (hD : matrixDetComplexDef_24) (hR : auxDef_6685) (h_step_18265 : matrixComplexDef_158)
    (h_step_53547 : matrixSubmoduleComplexDef_6) (hN : matrixComplexDef_61) (hT : auxDef_8486)
    (hS : matrixComplexDistDef_4) (h_step_21885 : matrixComplexDef_128)
    (h_step_19766 : auxDef_3796) (hF : auxDef_14173)
    (h_step_23692 : matrixComplexNormDef_15) (h_step_18954 : matrixComplexDistDef_3) (h_step_6228 : matrixDetComplexDef_53)
    (hJC : auxDef_11209) (hJP : auxDef_2423) (h_step_49945 : mvpolyMatrixLinIndepDef_3)
    (h_step_28127 : auxDef_2346) (hG : mvpolyIdealComplexDef_19)
    (h_step_31251 : mvpolyIdealComplexDef_54) (hH : mvpolyComplexEvalDef_36)
    (hL : mvpolyComplexDerivDef) (h_step_22929 : auxDef_3408) (hI : mvpolyFinrankIdealDef_4)
    (h_step_12344 : auxDef_759) : complexFinsetEvalDef_5 :=
  h_step_12344 (hJP hS h_step_18954) (h_step_28127 h_step_49945)
    (aux_lem_11635 hA hM hD hR h_step_18265 h_step_53547 hN hT hS h_step_21885 h_step_19766 hF) hS h_step_18954
    (hJC hA (aux_lem_17177 hA hM hD hR) h_step_6228 hS h_step_18954 h_step_23692) hG h_step_31251 (h_step_22929 hH hL) hI

theorem aux_lem_17164 (aux_sym_5952 : complexFinsetEvalDef_5) (hH : matrixComplexDef_103)
    (hC : auxDef_1068) (hO : auxDef_4727) : mvpolyComplexEvalDef_29 :=
  hO aux_sym_5952 (aux_lem_32869 hH hC)

end aux_sym_5167.aux_sym_6953
