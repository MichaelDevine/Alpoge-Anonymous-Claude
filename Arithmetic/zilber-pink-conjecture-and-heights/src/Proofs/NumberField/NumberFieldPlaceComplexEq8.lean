import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

private theorem complex_eq_lem_745 (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    (a : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((a : ℂ) ^ z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg ha]; exact Real.pi_pos.ne), conj_ofReal]

private theorem complex_eq_lem_50 (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← complex_eq_lem_745 Real.pi Real.pi_pos.le]
  simp [map_div₀, map_neg, map_ofNat]

private theorem complex_eq_lem_242 (s : ℂ) : Gammaℂ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℂ s) := by
  have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, ← Gamma_conj, h2,
    ← complex_eq_lem_745 (2 * Real.pi) (by positivity)]
  simp [map_neg, map_ofNat]

private theorem complex_eq_of_number_field_lem (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K (starRingEnd ℂ s) = starRingEnd ℂ (dedekindZeta K s) := by
  simp only [dedekindZeta, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [LSeries.term_def]
  split_ifs with h
  · simp
  · rw [map_div₀, conj_natCast]
    congr 1
    have := complex_eq_lem_745 (n : ℝ) n.cast_nonneg s
    simpa using this

theorem complex_eq_of_number_field_lem_2 (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K] (s : ℂ) :
    aux_sym_7919 hFE K (starRingEnd ℂ s) = starRingEnd ℂ (aux_sym_7919 hFE K s) := by
  have hd := complex_deriv_lem_117 hFE K
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (aux_sym_7919 hFE K (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hd (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have h_step_5611 (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (aux_sym_7919 hFE K (starRingEnd ℂ z)) = aux_sym_7919 hFE K z := by
    have hz' : 1 < (starRingEnd ℂ z).re := by rwa [conj_re]
    have h1 : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (starRingEnd ℂ z / 2) =
        starRingEnd ℂ (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2)) := by
      rw [← complex_eq_lem_745 _ (abs_nonneg _)]
      simp [map_div₀, map_ofNat]
    rw [complex_eq_lem_151 hFE K hz', complex_eq_lem_151 hFE K hz, h1, complex_eq_lem_50, complex_eq_lem_242, complex_eq_of_number_field_lem]
    simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_conj]
  have heq : Set.EqOn (fun z ↦ starRingEnd ℂ (aux_sym_7919 hFE K (starRingEnd ℂ z))) (aux_sym_7919 hFE K) Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq (hd.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) h_step_5611)
  have := heq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

end aux_sym_193

end AuxNs288
