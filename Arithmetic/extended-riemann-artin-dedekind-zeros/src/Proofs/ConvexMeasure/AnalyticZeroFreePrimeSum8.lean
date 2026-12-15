module

public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter

noncomputable def primeSumDef_8 (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def ZetaLSeriesNs32 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (primeSumDef_8 X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def integralDef_6 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (primeSumDef_8 (exp u) * exp (-u) - 1)

end AnalyticZeroFree
