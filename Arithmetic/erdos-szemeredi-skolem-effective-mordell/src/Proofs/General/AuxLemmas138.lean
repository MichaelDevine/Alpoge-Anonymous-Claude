module
public import Proofs.MvPolynomial.MvpolyMatrixDet47

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_17177 (hA : matrixDetComplexDef_61) (hM : matrixDetSumDef_9)
    (hD : matrixDetComplexDef_24) (hR : auxDef_6685) : matrixComplexDef_142 :=
  hR hA hM hD

theorem aux_lem_13897 (hA : matrixDetComplexDef_61)
    (h_step_18265 : matrixComplexDef_158) (hS : matrixSubmoduleComplexDef_6) (hN : matrixComplexDef_61)
    (hT : auxDef_8486) : matrixDetComplexDef_55 :=
  hT hA h_step_18265 hS hN

theorem aux_lem_13558 (hA : matrixDetComplexDef_61) (hM : matrixDetSumDef_9)
    (hD : matrixDetComplexDef_24) (hR : auxDef_6685) (h₁ : matrixComplexDef_158) (h₂ : matrixSubmoduleComplexDef_6)
    (h₃ : matrixComplexSumDef_20) (h₄ : matrixComplexExpDef_16) (h₅ : auxDef_6869)
    (hT : matrixDetComplexDef_49) (hP : auxDef_3962) : matrixComplexDef_107 :=
  hP hA (aux_lem_17177 hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem aux_lem_11635 (hA : matrixDetComplexDef_61)
    (hM : matrixDetSumDef_9) (hD : matrixDetComplexDef_24) (hR : auxDef_6685)
    (h_step_18265 : matrixComplexDef_158) (h_step_53547 : matrixSubmoduleComplexDef_6) (hN : matrixComplexDef_61) (hT : auxDef_8486)
    (hS : matrixComplexDistDef_4) (h_step_21885 : matrixComplexDef_128)
    (h_step_19766 : auxDef_3796) (hF : auxDef_14173) :
    matrixComplexDef_60 :=
  hF hA (aux_lem_17177 hA hM hD hR) h_step_21885
    (h_step_19766 hA (aux_lem_13897 hA h_step_18265 h_step_53547 hN hT) hS)

theorem aux_lem_23371 (hA : matrixDetComplexDef_61) (hM : matrixDetSumDef_9)
    (hD : matrixDetComplexDef_24) (hR : auxDef_6685) (h_step_18265 : matrixComplexDef_158) (h_step_53547 : matrixSubmoduleComplexDef_6)
    (hN : matrixComplexDef_61) (hT : auxDef_8486)
    (hS : matrixComplexDistDef_4) (h_step_21885 : matrixComplexDef_128)
    (h_step_19766 : auxDef_3796) (hF : auxDef_14173)
    (h_step_23692 : matrixComplexNormDef_15) (hC : auxDef_11494) (hP : auxDef_7258)
    (h_step_23456 : mvpolyComplexAevalDef_12) (hG : mvpolyIdealComplexDef_19) (aux_sym_5944 : mvpolyIdealComplexDef_54)
    (hH : mvpolyComplexEvalDef_36) (hL : mvpolyComplexDerivDef)
    (h_step_22929 : auxDef_3408) (hI : mvpolyFinrankIdealDef_4) (h_step_12344 : auxDef_7436) :
    complexFinsetEvalDef_3 :=
  h_step_12344 (hP hS) h_step_23456
    (aux_lem_11635 hA hM hD hR h_step_18265 h_step_53547 hN hT hS h_step_21885 h_step_19766 hF) hS
    (hC hA (aux_lem_17177 hA hM hD hR)
      (aux_lem_13897 hA h_step_18265 h_step_53547 hN hT) hS h_step_23692) hG aux_sym_5944 (h_step_22929 hH hL) hI

theorem aux_lem_32869 (hH : matrixComplexDef_103)
    (hO : auxDef_1068) : matrixComplexFinsetDef :=
  hO hH

theorem aux_lem_15526 (hA : matrixDetComplexDef_61) (hM : matrixDetSumDef_9)
    (hD : matrixDetComplexDef_24) (hR : auxDef_6685) (h_step_18265 : matrixComplexDef_158) (h_step_53547 : matrixSubmoduleComplexDef_6)
    (hN : matrixComplexDef_61) (hT : auxDef_8486)
    (hS : matrixComplexDistDef_4) (h_step_21885 : matrixComplexDef_128)
    (h_step_19766 : auxDef_3796) (hF : auxDef_14173)
    (h_step_23692 : matrixComplexNormDef_15) (h_step_9969 : matrixComplexDef_103) (h_step_49295 : matrixComplexDistDef_5)
    (h_step_24193 : matrixComplexOptionDef_11) (aux_sym_5944 : auxDef_13905)
    (hBC : auxDef_4449) (h_step_35973 : auxDef_1391)
    (h_step_18167 : mvpolyComplexAevalDef_15) (hG : mvpolyIdealComplexDef_19)
    (h_step_31251 : mvpolyIdealComplexDef_54) (hH : mvpolyComplexEvalDef_36)
    (hL : mvpolyComplexDerivDef) (h_step_22929 : auxDef_3408) (hI : mvpolyFinrankIdealDef_4)
    (h_step_12344 : auxDef_2264) : complexFinsetEvalDef :=
  h_step_12344 (h_step_35973 h_step_49295) h_step_18167
    (aux_lem_11635 hA hM hD hR h_step_18265 h_step_53547 hN hT hS h_step_21885 h_step_19766 hF)
    (aux_sym_5944 hA (aux_lem_17177 hA hM hD hR)
      (aux_lem_13897 hA h_step_18265 h_step_53547 hN hT) h_step_49295 h_step_24193) hS h_step_49295
    (hBC hA (aux_lem_17177 hA hM hD hR)
      (aux_lem_13897 hA h_step_18265 h_step_53547 hN hT) h_step_49295 h_step_23692 h_step_9969)
    hG h_step_31251 (h_step_22929 hH hL) hI

end aux_sym_5167.aux_sym_6953
