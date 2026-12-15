module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1718

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_of_prime_lem_12 {P : Nat.Primes} {Γ : Type} {Z : towerBound → Γ} {x t ρ : (w.A.res P).M.F} (hρ : ConvexMeasureConeNs2 Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (absDef_484 Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : norm_integral_eq_of_measurable_lem t ^ 2 + m ^ 2 - 2 * ε * m ≤ norm_integral_eq_of_measurable_lem x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + norm_integral_eq_of_measurable_lem t + 1) := by
  have hc := closed_abs_eq_lem_2 (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := convex_measure_le_of_closed_lem hc.1 hc.2 x
  have key := h5 ρ hρ
  have h_step_hyp_13888 : absDef_484 Z x = CoreArithmeticNs176.proj {y | ConvexMeasureConeNs2 Z y} x := rfl
  rw [← h_step_hyp_13888, show tensorLiouvilleDef_126 x ρ = (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := absDef_484 Z x with h_step_hyp_616
  have hpn : norm_integral_eq_of_measurable_lem p ≤ norm_integral_eq_of_measurable_lem t + ε := by
    have := dist_triangle p t 0
    simp only [norm_integral_eq_of_measurable_lem] at *
    linarith
  have hpn0 : 0 ≤ norm_integral_eq_of_measurable_lem p := dist_nonneg
  have h_le_hyp_9706 : 0 ≤ norm_integral_eq_of_measurable_lem t := dist_nonneg
  have core_arithmetic_exists_lem_828 : 0 ≤ dist x ρ := dist_nonneg
  have has_deriv_eq_lem_62 : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hx 2
  have hp2 : norm_integral_eq_of_measurable_lem p ^ 2 ≤ (norm_integral_eq_of_measurable_lem t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * norm_integral_eq_of_measurable_lem t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have h_eq_hyp_6180 := dist_triangle ρ p t
  have polynomial_rings_eq_lem_496 : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg h_eq_hyp_6180 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1718
