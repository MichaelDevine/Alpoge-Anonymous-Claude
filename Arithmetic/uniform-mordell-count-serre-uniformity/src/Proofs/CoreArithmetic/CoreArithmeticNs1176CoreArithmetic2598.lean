module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

def coreArithmeticDef_2598 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end CoreArithmeticNs1176
