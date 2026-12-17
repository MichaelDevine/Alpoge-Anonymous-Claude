module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly119

@[expose] public section

namespace AuxNs3019

theorem aux_lem_7687 (aux_sym_8200 : mvpolyTendstoNhdsDef)
    (h_step_53226 : mvpolyPrimeEvalDef_5) (hper : auxDef_13074) (h_step_5316 : auxDef_5663)
    (h_step_20222 : polyAlgHomDef_19) (hroots : polyPrimeDef_3) (hmid : auxDef_3083)
    (h_step_8435 : finsetDef_18) (h_step_37040 : auxDef_3797) (htail : auxDef_7181)
    (h_step_15128 : polyDef_133) (htop : auxDef_4291) :
    auxDef_11114 := fun h_step_3470 =>
  htop (h_step_5316 aux_sym_8200 h_step_53226 hper) h_step_15128 (htail h_step_20222 (hmid hroots) h_step_8435 (h_step_37040 h_step_3470))

theorem aux_lem_25165 (h_step_20222 : polyAlgHomDef_19)
    (hroots : polyPrimeDef_3) (hpos : auxDef_10337) :
    polyPrimeEvalDef_12 :=
  hpos h_step_20222 hroots

theorem aux_lem_11853 (h_step_54498 : auxDef_11114)
    (hpos : polyPrimeEvalDef_12) (hinf : auxDef_11725) :
    auxDef_3574 := fun h_step_3470 =>
  hinf (h_step_54498 h_step_3470) hpos

theorem aux_lem_31186 (h_step_54498 : auxDef_11114)
    (aux_sym_1515 : auxDef_3187) (hsq : auxDef_12937) :
    auxDef_9840 := fun h_step_3470 =>
  hsq (h_step_54498 h_step_3470) aux_sym_1515

theorem aux_lem_23544 (aux_sym_8200 : mvpolyTendstoNhdsDef)
    (h_step_53226 : mvpolyPrimeEvalDef_5) (hper : auxDef_13074) (h_step_5316 : auxDef_5663)
    (h_step_20222 : polyAlgHomDef_19) (hroots : polyPrimeDef_3) (hmid : auxDef_3083)
    (h_step_8435 : finsetDef_18) (h_step_54293 : mvpolyZmodPrimeDef_2) (helim : mvpolySumDef_9)
    (h_step_45391 : auxDef_8834) (aux_sym_5024 : auxDef_4439)
    (h_step_39377 : auxDef_7106) (h_step_55511 : numberFieldPolyPrimeDef_3)
    (h_step_25307 : numberFieldPolyPrimeDef) (h_step_10148 : auxDef_9562) (h_step_13691 : numberFieldPolyCoeffDef_3)
    (h_step_5468 : intermediateFieldNumberFieldPolyDef_4) (h_step_54498 : auxDef_3485)
    (h_step_35296 : auxDef_11185) (h_step_14008 : mvpolyDef_150)
    (hsep : auxDef_4359) (h_step_4727 : auxDef_7550)
    (htail : auxDef_1644) (htop : auxDef_3847) :
    auxDef_13929 := fun h_step_39849 =>
  htop (h_step_5316 aux_sym_8200 h_step_53226 hper)
    (htail (h_step_4727 (h_step_39377 (aux_sym_5024 helim (h_step_45391 h_step_54293)))
      (h_step_35296 (hmid hroots) h_step_8435
        (h_step_54498 h_step_55511 h_step_25307 (h_step_10148 h_step_39849) h_step_13691 h_step_5468))
      h_step_14008 (hsep h_step_20222)))

end AuxNs3019
