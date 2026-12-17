import Proofs.NumberField.NumberFieldMvpoly11
import Proofs.General.AuxLeLemmas156

namespace aux_sym_5167.E
open aux_sym_349 aux_sym_4157

namespace AuxNs6786

variable {h y c c' a b : ℕ}

theorem AuxNs1162.exp (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : AuxNs1162 h y 0 k)
include hy hk

omit hy hk

end AuxNs6786
open AuxNs6786

end aux_sym_5167.E
