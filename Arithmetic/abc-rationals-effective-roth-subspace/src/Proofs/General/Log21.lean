import Proofs.NumberField.NumberFieldPlaceFinrank58

namespace aux_sym_5167.AuxNs191.AuxNs380

def singleBoundInternal (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def auxDef_13441 : Prop := auxDef_11875 singleBoundInternal fun n => 4 ^ n * (n + 1) ^ 2

end aux_sym_5167.AuxNs191.AuxNs380
