module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom43

public section

namespace AuxNs3019

theorem aux_lem_32793 : auxDef_4291 := by
  intro h_step_5316 h_step_15128 htail f hf k hk
  exact (h_step_15128 f).2 k (by omega) (h_step_5316 1 _ k hk ((h_step_15128 f).1 (htail f hf)))

end AuxNs3019
