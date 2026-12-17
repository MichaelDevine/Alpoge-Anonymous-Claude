module
public import Proofs.NumberField.NumberFieldFinrankIdeal3
public import Proofs.NumberField.NumberFieldMvpolyFinrank28

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def auxDef_9847 : Prop :=
  numberFieldMvpolyFinrankDef_96 → mvpolyAevalSumDef → numberFieldFinrankPrimeDef_8 → numberFieldFinrankIdealDef_14 → numberFieldFinrankIdealDef_19 → numberFieldFinrankLogDef_33 →
    mvpolyEvalDef_19

def auxDef_6638 : Prop := mvpolyEvalDef_19 → mvpolyEvalDef_26

end aux_sym_5167.AuxNs2404
