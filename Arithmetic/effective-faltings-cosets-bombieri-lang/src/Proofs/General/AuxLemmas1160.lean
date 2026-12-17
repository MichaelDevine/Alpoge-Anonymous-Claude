module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543

def auxDef_6815 : Prop := ∀ G : ℕ → ℕ, aux_sym_5167.V.aux_sym_956.auxDef_7548 G → numberFieldMvpolyAevalDef_8

def auxDef_7145 : Prop := aux_sym_5167.V.AuxNs289.intermediateFieldFinsetDef → auxDef_4627

def auxDef_4586 : Prop := auxDef_4627 → AuxNs3019.AuxNs6255.auxDef_5886 → AuxNs3019.AuxNs6255.AuxNs1765 →
  AuxNs3019.AuxNs6255.kaehlerSubmoduleLinIndepDef_2 → auxDef_65

def AuxNs550 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, aux_sym_5167.AuxNs191.AuxNs380.auxDef_7604 A → AuxNs3655 (A 2 1 0 + A 3 1 0)

end aux_sym_5167.AuxNs288.AuxNs2543
