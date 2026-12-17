module

public import Proofs.Measure.MeasureIntegralPrime3
public import Proofs.Measure.MeasureIntegralComplex20

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

noncomputable def auxDef_2503 (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def integralDef_11 (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, auxDef_2503 u

def AuxNs4325 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def primeEventuallyFilterDef_4 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def auxDef_9133 : ℝ → ℝ :=
  integralSumDef ![12, -24, 12] ![1, 2, 3] integralExpDef_2

end aux_sym_9833
