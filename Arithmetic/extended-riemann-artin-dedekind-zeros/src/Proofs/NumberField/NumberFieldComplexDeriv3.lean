module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace aux_sym_9833

open NumberField

def numberFieldComplexDerivDef_6 (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def numberFieldDef_166 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], numberFieldComplexDerivDef_6 K (1 / 2)

end aux_sym_9833
