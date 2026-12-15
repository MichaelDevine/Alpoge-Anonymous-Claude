module

public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeSum8
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegralLe

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

noncomputable def convexMeasureDef_168 (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def integralDef_44 (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, convexMeasureDef_168 u

def ZetaLSeriesNs38 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def IsLogPrimeSumEventuallyPred2 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def convexMeasureDef_586 : ℝ → ℝ :=
  IsSumIntegralLePred ![12, -24, 12] ![1, 2, 3] integralDef_6

end AnalyticZeroFree
