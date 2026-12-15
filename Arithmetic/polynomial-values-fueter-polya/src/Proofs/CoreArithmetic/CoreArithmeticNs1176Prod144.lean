module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmetic1772
public import Proofs.CoreArithmetic.ModularFormDiscr10
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace CoreArithmeticNs1176

def prodDef_144 (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ coreArithmeticDef_1772 m, (X - C (discrDef_10 (coreArithmeticDef_1466 x τ)))

end CoreArithmeticNs1176
