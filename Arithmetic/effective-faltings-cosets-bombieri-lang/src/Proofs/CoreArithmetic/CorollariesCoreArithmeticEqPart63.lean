module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_14090 : IsPolynomialRingsExistsPred240 := by
  rintro ⟨K, hK⟩
  refine (Set.finite_Iic ⌊K ^ 4⌋₊).subset fun n ⟨h₀, h₁, h₂⟩ => ?_
  refine Nat.le_floor (le_trans ?_ (hK n h₀ h₁ h₂))
  exact_mod_cast Nat.le_succ n

end Corollaries
