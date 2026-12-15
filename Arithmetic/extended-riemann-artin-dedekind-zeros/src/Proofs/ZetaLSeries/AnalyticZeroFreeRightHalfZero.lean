module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace AnalyticZeroFree

open NumberField

def HasRightHalfZeroFreeContinuation (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def AllNumberFieldsZeroFreeAboveHalf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], HasRightHalfZeroFreeContinuation K (1 / 2)

end AnalyticZeroFree
