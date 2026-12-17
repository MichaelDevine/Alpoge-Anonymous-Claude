module
public import Proofs.General.AuxLemmas160

@[expose] public section

namespace aux_sym_4157

def auxDef_12648 : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def auxDef_11047 : Prop := ∀ d t : ℕ, aux_sym_6738 d (1 / (t + 1)) (aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end aux_sym_4157
