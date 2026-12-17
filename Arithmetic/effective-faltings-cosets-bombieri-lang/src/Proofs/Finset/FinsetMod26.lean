module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_25405 : auxDef_12594 := fun m => by
  simp only [aux_sym_9553, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors,
    Nat.factors_eq, Nat.primeFactors]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end AuxNs3019
