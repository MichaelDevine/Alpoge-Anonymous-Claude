module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq4
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq5
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLt2
public import Proofs.General.LogLt

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_lem_25488 (h_step_18817 : weierstrassNumberFieldDef_13)
    (h_step_22293 : auxDef_4214) (h_step_4434 : weierstrassNumberFieldFinrankDef_29) (h_step_400 : weierstrassNumberFieldLogDef_5)
    (h_step_31185 : auxDef_5115) (h_step_3406 : auxDef_9956) (hU : auxDef_122) :
    weierstrassNumberFieldFinrankDef_61 ∧ weierstrassNumberFieldFinrankDef_42 :=
  h_step_3406 fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, h_step_31185 d ε A hε hε' hA (h_step_22293 h_step_18817) h_step_4434 h_step_400⟩

private theorem aux_lem_12538 (h_step_18817 : weierstrassNumberFieldDef_13)
    (h_step_22293 : auxDef_4214) (h_step_4434 : weierstrassNumberFieldFinrankDef_29) (h_step_400 : weierstrassNumberFieldLogDef_5)
    (h_step_31185 : auxDef_11261) (h_step_3406 : auxDef_1374) (hU : auxDef_2601) :
    weierstrassNumberFieldFinrankDef_68 ∧ weierstrassNumberFieldFinrankDef_63 :=
  h_step_3406 fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, h_step_31185 d ε C hε hε' hC (h_step_22293 h_step_18817) h_step_4434 h_step_400⟩

theorem aux_lem_20308 : auxDef_1568 := fun hU ↦
  (aux_lem_25488 aux_lem_27199 aux_lem_5268
    aux_lem_25118 aux_lem_31070 aux_lem_12766 aux_lem_32810 hU).1

theorem aux_lem_20414 : auxDef_4149 := fun hU ↦
  (aux_lem_25488 aux_lem_27199 aux_lem_5268
    aux_lem_25118 aux_lem_31070 aux_lem_12766 aux_lem_32810 hU).2

theorem aux_lem_6137 : auxDef_1730 := fun hU ↦
  (aux_lem_12538 aux_lem_27199 aux_lem_5268
    aux_lem_25118 aux_lem_31070 aux_lem_3099 aux_lem_23531
    hU).1

theorem aux_lem_26859 : auxDef_4802 := fun hU ↦
  (aux_lem_12538 aux_lem_27199 aux_lem_5268
    aux_lem_25118 aux_lem_31070 aux_lem_3099 aux_lem_23531
    hU).2

end AuxNs3019
