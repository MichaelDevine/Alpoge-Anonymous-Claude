module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly21
public import Proofs.General.AuxLemmas1199
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace18
public import Proofs.NumberField.NumberFieldMvpoly6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly102

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open aux_sym_5167.AuxNs1607

def AuxNs4760 : Prop :=
  auxDef_9661 → numberFieldDef_163 → subfieldCoeffDef → AuxNs4115 → intermediateFieldAlgHomDef_6 → intermediateFieldNumberFieldAlgHomDef_8 →
    numberFieldFinrankDef_69

def AuxNs5579 : Prop := auxDef_9661 → numberFieldDef_163 → numberFieldDef_97

def AuxNs964 : Prop :=
  intermediateFieldNumberFieldFinrankDef_50 → AuxNs6809 → intermediateFieldNumberFieldFinrankDef_29 → AuxNs4041 → intermediateFieldNumberFieldFinrankDef_19 auxDef_7437

def AuxNs1024 : Prop := Primrec auxDef_7437

def AuxNs2268 : Prop := ∀ B : ℕ → ℕ → ℕ, Primrec₂ B → Primrec₂ (auxDef_13755 B)

end aux_sym_5167.AuxNs1607.AuxNs3439
