import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart3
import Proofs.ConvexMeasure.DeductionNormLe326
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart4

namespace Deduction
namespace Core
namespace ConvexMeasureNs42

open Complex Filter Topology MeasureTheory

theorem convex_measure_eq_zero_of_integral_lem_2 (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, integralDef_8 x (2 + t * I) = 0 := by
  have h := convex_measure_eq_of_integral_lem_8 x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [IsCoreArithmeticLePred88]

theorem integrable_eq_lem_72 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => integralDef_8 x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have coeff_ne_zero_of_val_lem : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have h_step_hyp_11710 : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := coeff_ne_zero_of_val_lem t
    rw [h, norm_zero] at this
    linarith
  refine ((integrable_measurable_eq_lem_2 x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (integrable_measurable_eq_lem_2 x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) h_step_hyp_11710).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (coeff_ne_zero_of_val_lem t)

private lemma sum_eq_of_matrix_lem_118 (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma integral_eq_lem_302 (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [sum_eq_of_matrix_lem_118]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem convex_measure_eq_of_integral_lem_18 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, integralDef_8 x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * integralDef_8 x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      integralDef_8 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖integralDef_8 x (2 + t * I)‖) := (integrable_measurable_eq_lem_2 x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => integralDef_8 x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (integrable_measurable_eq_lem_2 x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have h_step_hyp_21172 : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖integralDef_8 x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖integralDef_8 x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h_step_hyp_21172, sum_eq_of_matrix_lem_118]
  have core_arithmetic_prop_lem_2390 : (∫ t : ℝ, integralDef_8 x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), integralDef_8 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, integral_eq_lem_302 ρ hρ t, mul_one_div]
  have core_arithmetic_prop_lem_2588 : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, integralDef_8 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((IsCoreArithmeticLePred88 x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have h_ne_zero_hyp_1544 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_1544.ne'
    have h_eq_hyp_9734 : ∀ t : ℝ, integralDef_8 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * integralDef_8 x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [h_eq_hyp_9734]
    rw [integral_const_mul, convex_measure_eq_of_integral_lem_8 x hx u h_ne_zero_hyp_1544]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (IsCoreArithmeticLePred88 x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have h_step_hyp_61118 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : IsCoreArithmeticLePred88 x u = 0 := by
      unfold IsCoreArithmeticLePred88
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [core_arithmetic_prop_lem_2390, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi core_arithmetic_prop_lem_2588,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    integralDef_8, intervalIntegral.integral_of_le (by linarith)]

end ConvexMeasureNs42
end Core
end Deduction
