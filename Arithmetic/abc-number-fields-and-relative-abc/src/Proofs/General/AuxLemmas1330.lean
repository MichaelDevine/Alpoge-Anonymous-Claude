import Proofs.General.AuxLemmas1307
import Proofs.NumberField.NumberFieldFinrankLog45

section

namespace aux_sym_4157

def SharpInequalityAllDegreesInternal : Prop := ∀ d n : ℕ,
  SharpInequalityAtInternal d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end aux_sym_4157
