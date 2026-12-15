module

public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegrableIff2

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology
open AnalyticZeroFree.ConvexMeasureNs1146

theorem analytic_abs_lt_of_integrable_lem {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (diff_on_diff_lt_of_integrable_lem hint).analyticOnNhd (integrable_abs_lt_lem σ₀)

end AnalyticZeroFree
