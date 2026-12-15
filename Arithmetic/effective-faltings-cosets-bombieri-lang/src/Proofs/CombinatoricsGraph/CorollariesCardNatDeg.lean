module

public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

namespace Corollaries

open Polynomial

theorem card_nat_deg_eq_lem : IsSeparableNatDegEqPred := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [prodDef_96, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end Corollaries
