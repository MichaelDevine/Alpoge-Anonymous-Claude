module

public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_14432 : auxDef_1520 := by
  intro ε K K' hK h a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans (mul_le_mul_of_nonneg_right hK (by positivity))

end AuxNs3019
