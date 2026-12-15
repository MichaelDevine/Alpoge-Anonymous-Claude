import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.CoreArithmetic.DeductionAnalyticOrderNormPart2
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart5
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart2
import Proofs.ConvexMeasure.DeductionSqrtEq16
import Proofs.ConvexMeasure.DeductionConvexMeasureLePart3

namespace Deduction
namespace Core

open Complex MeasureTheory

theorem zeta_lseries_prop_of_sum_lem_4 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : IsLseriesDiffExpExistsPred F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (integralDef_8 x 1 + integralDef_8 x 0) - (a : ℂ) * ∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ) + 1)) - analyticOrderSumDef F (integralDef_8 x) := by
  obtain ⟨hd, hgr, hz, -, hc, diff_on_diff_exists_lem_8⟩ := hF
  have hG : IsExpNormExistsPred18 F := hgr
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have h_step_hyp_45128 : ∀ t : ℝ, LSeries c (2 + t * I) =
      logDef_58 m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [diff_on_diff_exists_lem_8 _ (by rw [core_arithmetic_eq_of_has_deriv_lem_2 t]; norm_num)]
    ring
  let linear_recurrence_eq_lem_96 : ℝ → ℂ := fun t => integralDef_8 x (2 + t * I)
  let matrixLinearDef_936 : ℝ → ℂ := fun t => integralDef_8 x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => integralDef_8 x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * integralDef_8 x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * integralDef_8 x (2 + t * I)
  let linear_recurrence_eq_lem_476 : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * integralDef_8 x (2 + t * I)
  have core_arithmetic_le_lem_4728 : Integrable matrixLinearDef_936 := ConvexMeasureNs42.integrable_eq_lem_72 x hx 0 (by norm_num)
  have core_arithmetic_le_lem_2850 : Integrable g1 := ConvexMeasureNs42.integrable_eq_lem_72 x hx 1 (by norm_num)
  have core_arithmetic_le_lem_3670 : Integrable linear_recurrence_eq_lem_96 := ConvexMeasureNs42.integrable_measurable_eq_lem_2 x hx
  have core_arithmetic_le_lem_3792 : Integrable h0 := ConvexMeasureNs42.integrable_eq_lem_36 x hx 0 (by norm_num)
  have core_arithmetic_le_lem_5312 : Integrable h1 := ConvexMeasureNs42.integrable_eq_lem_36 x hx 1 le_rfl
  have core_arithmetic_le_lem_5848 : Integrable linear_recurrence_eq_lem_476 := ConvexMeasureNs42.integrable_eq_of_diff_lem F hd hG hz x hx
  have v1 : ∫ t, matrixLinearDef_936 t = 2 * Real.pi * integralDef_8 x 0 := ConvexMeasureNs42.convex_measure_eq_of_integral_lem_18 x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * integralDef_8 x 1 := ConvexMeasureNs42.convex_measure_eq_of_integral_lem_18 x hx 1 (by norm_num)
  have v3 : ∫ t, linear_recurrence_eq_lem_96 t = 0 := ConvexMeasureNs42.convex_measure_eq_zero_of_integral_lem_2 x hx
  have matrix_linear_le_lem_1238 : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    ConvexMeasureNs42.convex_measure_prop_of_sum_integral_lem x hx 0 (by norm_num)
  have primeSpectrumIdealPrimeDef_4 : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    ConvexMeasureNs42.convex_measure_prop_of_sum_integral_lem x hx 1 le_rfl
  have v6 : ∫ t, linear_recurrence_eq_lem_476 t = 2 * Real.pi * analyticOrderSumDef F (integralDef_8 x) :=
    ConvexMeasureNs42.convex_measure_eq_of_diff_integral_lem F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * integralDef_8 x (2 + t * I) =
      (m : ℂ) * matrixLinearDef_936 t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * linear_recurrence_eq_lem_96 t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - linear_recurrence_eq_lem_476 t := by
    intro t
    simp only [linear_recurrence_eq_lem_96, matrixLinearDef_936, g1, h0, h1, linear_recurrence_eq_lem_476]
    rw [h_step_hyp_45128 t]
    unfold logDef_58
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := ConvexMeasureNs42.lseries_sum_mem_of_norm_integral_lem c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have mvpolyPolyDef_950 : Integrable (fun t => (m : ℂ) * matrixLinearDef_936 t) := core_arithmetic_le_lem_4728.const_mul _
  have core_arithmetic_eq_lem_9840 : Integrable (fun t => (m : ℂ) * g1 t) := core_arithmetic_le_lem_2850.const_mul _
  have prop_fld_68 : Integrable (fun t => ((Real.log Q : ℂ) / 2) * linear_recurrence_eq_lem_96 t) := core_arithmetic_le_lem_3670.const_mul _
  have prop_fld_1064 : Integrable (fun t => (a : ℂ) * h0 t) := core_arithmetic_le_lem_3792.const_mul _
  have h_eq_hyp_8928 : Integrable (fun t => (b : ℂ) * h1 t) := core_arithmetic_le_lem_5312.const_mul _
  have h_integrable_hyp_126 : Integrable (fun t => (m : ℂ) * matrixLinearDef_936 t + (m : ℂ) * g1 t) := mvpolyPolyDef_950.add core_arithmetic_eq_lem_9840
  have h_integrable_hyp_148 : Integrable (fun t => (m : ℂ) * matrixLinearDef_936 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * linear_recurrence_eq_lem_96 t) := h_integrable_hyp_126.add prop_fld_68
  have h_integrable_hyp_34 : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := prop_fld_1064.add h_eq_hyp_8928
  have h_integrable_hyp_12 : Integrable (fun t => (m : ℂ) * matrixLinearDef_936 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * linear_recurrence_eq_lem_96 t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := h_integrable_hyp_148.add h_integrable_hyp_34
  rw [integral_sub h_integrable_hyp_12 core_arithmetic_le_lem_5848, integral_add h_integrable_hyp_148 h_integrable_hyp_34, integral_add h_integrable_hyp_126 prop_fld_68, integral_add mvpolyPolyDef_950 core_arithmetic_eq_lem_9840,
    integral_add prop_fld_1064 h_eq_hyp_8928, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end Deduction
