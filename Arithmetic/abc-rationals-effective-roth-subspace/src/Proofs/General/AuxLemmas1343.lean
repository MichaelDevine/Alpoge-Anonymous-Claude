import Proofs.NumberField.NumberFieldFinrankIdeal23
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation84

namespace aux_sym_4781

open aux_sym_4157

theorem aux_lem_19002 (h : auxDef_9005) : auxDef_7018 :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end aux_sym_4781
