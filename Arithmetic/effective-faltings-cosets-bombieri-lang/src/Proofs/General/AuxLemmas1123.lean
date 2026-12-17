module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

theorem aux_lem_18245 : auxDef_7208 := by
  rintro ⟨K, hK⟩
  refine (Set.finite_Iic ⌊K ^ 4⌋₊).subset fun n ⟨h₀, h₁, h₂⟩ => ?_
  refine Nat.le_floor (le_trans ?_ (hK n h₀ h₁ h₂))
  exact_mod_cast Nat.le_succ n

end AuxNs3019
