import Proofs.WittVector.WittMvpolyMatrix4

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_22367 (chain : submoduleIUnionDef) (mono : AuxNs3842) (aux_sym_9186 : primeDef_171)
    (change : AuxNs1417) (weight : AuxNs4319) (degree : AuxNs2076) (aux_sym_2624 : primeDef_176)
    (aux_sym_3914 : AuxNs6299) (h_step_40239 : AuxNs5440) (top : AuxNs2006) (aux_sym_900 : AuxNs5563)
    (aux_sym_3781 : AuxNs650) (aux_sym_5421 : AuxNs5897) (inverse : auxDef_4769) (aux_sym_7831 : AuxNs6526)
    (shift : AuxNs1468) (step : AuxNs4852) (aux_sym_4734 : AuxNs2814) (aux_sym_9406 : AuxNs3188) :
    auxDef_1996 := by
  intro span linear aux_sym_10631 normal aux_sym_7565 aux_sym_10066 G hG
  have inv := inverse span
  exact aux_sym_9406 chain span weight aux_sym_3914 h_step_40239 degree
    (step span aux_sym_10631 weight (top span normal mono weight h_step_40239)
      (aux_sym_5421 span linear aux_sym_10631 aux_sym_10066 weight (aux_sym_900 span aux_sym_7565 aux_sym_2624 weight)
        (aux_sym_3781 span linear change))
      (aux_sym_7831 span linear change inv))
    (shift span linear aux_sym_9186 weight inv) G (aux_sym_4734 span degree G hG)

end aux_sym_5167.AuxNs1036
