import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10

namespace aux_sym_5167.AuxNs6291.AuxNs395

theorem aux_lem_324 (h1 : auxDef_11833) (h2 : auxDef_8409) (h3 : auxDef_3809) (h4 : auxDef_9797) (h5 : auxDef_13391) (aux_sym_10106 : auxDef_5094)
    (h7 : auxDef_6485) (h_step_21241 : auxDef_8297) (h_step_256 : auxDef_10257) (k : AuxStruct41) (b : AuxNs203) :
    finrankDef_39 ∧ finrankAlgHomComplexDef ∧ intermediateFieldFinrankComplexDef ∧ auxDef_4237 :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), h_step_21241 k f (aux_sym_10106 k v f), h_step_256 k v f⟩

end aux_sym_5167.AuxNs6291.AuxNs395
