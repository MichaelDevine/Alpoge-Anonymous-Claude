module
public import Proofs.IntermediateField.IntermediateFieldNumberField4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open NumberField AuxNs4886

def intermediateFieldNumberFieldDef_4 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AuxNs6036 K) (𝒩 : AuxNs4412 A (𝓞 K)), A.dim = g ∧ auxDef_7089 𝒩

end aux_sym_5167.aux_sym_6953.AuxNs4104
