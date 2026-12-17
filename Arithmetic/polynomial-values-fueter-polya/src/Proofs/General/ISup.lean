module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

def iSupDef_5 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end aux_sym_3002
