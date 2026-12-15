module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace ModularForm

def discrDef_10 (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

end ModularForm
