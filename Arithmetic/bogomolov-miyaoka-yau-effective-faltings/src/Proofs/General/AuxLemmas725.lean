module
public import Proofs.NumberField.NumberFieldMvpolyFinrank69
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45

@[expose] public section

namespace AuxNs3019.AuxNs3294

def AuxNs961 : Prop := AuxNs6160 → ∀ A B, numberFieldMvpolyFinrankDef_12 A B →
  numberFieldMvpolyFinrankDef_121 (fun g => 3 * A (aux_sym_8316 g)) fun g d => B (aux_sym_8316 g) d + A (aux_sym_8316 g) * aux_sym_8316 g * d

def AuxNs888 : Prop := ∀ A B, numberFieldMvpolyFinrankDef_121 A B →
  numberFieldMvpolyFinrankDef_8 (fun g => A (aux_sym_8316 g) * aux_sym_8316 g ^ 4)
    fun g d => B (aux_sym_8316 g) d + A (aux_sym_8316 g) * aux_sym_8316 g ^ 5 * d

end AuxNs3019.AuxNs3294
