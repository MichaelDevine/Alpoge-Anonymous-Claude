module

public import Proofs.Measure.MeasurableMeasureIntegrableIff2

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology
open aux_sym_9833.AuxNs3680

theorem integral_complex_lt_of_integrable_lem {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (complex_deriv_lt_of_integrable_lem_2 hint).analyticOnNhd (complex_lt_lem_6 σ₀)

end aux_sym_9833
