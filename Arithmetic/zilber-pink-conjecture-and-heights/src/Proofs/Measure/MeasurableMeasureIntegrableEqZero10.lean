import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureComplexFilterEq2
import Proofs.Measure.MeasureIntegrableIntegralEqZero13

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

theorem integral_eq_zero_lem_11 (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, integralComplexDef_3 x (2 + t * I) = 0 := by
  have h := integral_complex_eq_lem_8 x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [auxDef_2695]

theorem integrable_of_complex_lem_2 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => integralComplexDef_3 x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have aux_sym_8036 : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have h_step_10306 : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := aux_sym_8036 t
    rw [h, norm_zero] at this
    linarith
  refine ((integrable_lem_20 x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (integrable_lem_20 x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) h_step_10306).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (aux_sym_8036 t)

private lemma of_complex_lem_341 (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma integral_complex_eq_lem_12 (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [of_complex_lem_341]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem integral_eq_of_complex_lem_10 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, integralComplexDef_3 x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * integralComplexDef_3 x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      integralComplexDef_3 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖integralComplexDef_3 x (2 + t * I)‖) := (integrable_lem_20 x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => integralComplexDef_3 x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (integrable_lem_20 x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have h_step_18726 : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖integralComplexDef_3 x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖integralComplexDef_3 x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h_step_18726, of_complex_lem_341]
  have aux_sym_6716 : (∫ t : ℝ, integralComplexDef_3 x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), integralComplexDef_3 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, integral_complex_eq_lem_12 ρ hρ t, mul_one_div]
  have aux_sym_7381 : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, integralComplexDef_3 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((auxDef_2695 x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have h_step_42436 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast h_step_42436.ne'
    have h_step_55675 : ∀ t : ℝ, integralComplexDef_3 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * integralComplexDef_3 x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [h_step_55675]
    rw [integral_const_mul, integral_complex_eq_lem_8 x hx u h_step_42436]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (auxDef_2695 x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have h_step_54074 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : auxDef_2695 x u = 0 := by
      unfold auxDef_2695
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [aux_sym_6716, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi aux_sym_7381,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    integralComplexDef_3, intervalIntegral.integral_of_le (by linarith)]

end AuxNs147
end Core
end AuxNs288
