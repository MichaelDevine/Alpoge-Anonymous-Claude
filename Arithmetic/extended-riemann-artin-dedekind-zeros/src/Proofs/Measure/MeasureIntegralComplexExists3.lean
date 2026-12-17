module

public import Proofs.Measure.MeasureIntegralPrime3
public import Proofs.Measure.MeasureIntegralPrime9
public import Proofs.Measure.MeasureIntegrableIntegral98
public import Proofs.Measure.MeasureIntegrableIntegral72

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem nnreal_exists_lem_8 :
    ∃ L : NNReal, LipschitzOnWith L integralExpDef_2 (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := continuous_exp_lem_4
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, integralExpDef_2, integralExpDef_2,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => primeLogFinsetDef_12 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact exp_le_lem_139 u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem integral_complex_lem_26 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralExpDef_2 t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [integral_complex_lem_11 hs, integral_complex_lem_21 hs,
    integral_complex_lem_30 (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end aux_sym_9833
