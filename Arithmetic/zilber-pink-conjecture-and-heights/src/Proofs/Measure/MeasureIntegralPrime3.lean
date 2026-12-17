module

public import Mathlib

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter

noncomputable def primeLogFinsetDef_12 (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def AuxNs3799 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (primeLogFinsetDef_12 X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def integralExpDef_2 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (primeLogFinsetDef_12 (exp u) * exp (-u) - 1)

end aux_sym_9833
