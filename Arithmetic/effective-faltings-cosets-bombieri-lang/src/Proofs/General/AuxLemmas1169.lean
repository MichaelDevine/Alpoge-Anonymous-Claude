module
public import Proofs.General.AuxLemmas160

@[expose] public section

namespace aux_sym_4157

def auxDef_2432 : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 3 (10 ^ 6 * (n + 2)) : ℕ)

def auxDef_9993 : Prop := ∀ d t : ℕ, aux_sym_6738 d (1 / (t + 1)) (aux_sym_8097 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end aux_sym_4157
