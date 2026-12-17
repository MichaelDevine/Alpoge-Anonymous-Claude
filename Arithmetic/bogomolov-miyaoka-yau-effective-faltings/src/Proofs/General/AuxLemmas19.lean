import Mathlib

namespace aux_sym_5167.E.AuxNs377

def aux_sym_8097 : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ aux_sym_8097 m n

end aux_sym_5167.E.AuxNs377
