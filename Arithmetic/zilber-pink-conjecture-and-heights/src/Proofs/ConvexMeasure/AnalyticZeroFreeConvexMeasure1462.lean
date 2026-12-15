module

public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeSum8
public import Proofs.ConvexMeasure.AnalyticZeroFreePadicLogPrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeDeriv22
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeSum

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

theorem convex_measure_prop_lem_1462 :
    ∃ L : NNReal, LipschitzOnWith L integralDef_6 (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := convex_measure_eq_of_cont_lem_10
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, integralDef_6, integralDef_6,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => primeSumDef_8 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_le_lem_944 u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem log_prime_sum_eq_lem_2 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [integral_eq_lem_112 hs, integral_eq_lem_286 hs,
    log_prime_prop_of_sum_integral_lem_2 (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end AnalyticZeroFree
