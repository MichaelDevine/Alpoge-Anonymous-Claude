module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace aux_sym_4157

def aux_sym_8097 : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ aux_sym_8097 h x

def auxDef_7864 : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 10 (2 ^ 15 * (n + 2)) : ℕ)

def auxDef_5742 : Prop := ∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (aux_sym_8097 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end aux_sym_4157
