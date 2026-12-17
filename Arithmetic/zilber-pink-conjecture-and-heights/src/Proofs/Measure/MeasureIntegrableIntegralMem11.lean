import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Measure.MeasurableMeasureIntegrableEqZero10
import Proofs.Measure.MeasureIntegrableIntegralEqZero12
import Proofs.Measure.MeasureIntegrableIntegralEq81
import Proofs.Measure.MeasureIntegrableIntegralLe83

namespace AuxNs288
namespace Core

open Complex MeasureTheory

theorem complex_finset_mem_lem_7 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : complexDerivNormDef_18 F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (integralComplexDef_3 x 1 + integralComplexDef_3 x 0) - (a : ℂ) * ∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + 1)) - complex_sum_aux F (integralComplexDef_3 x) := by
  obtain ⟨hd, hgr, hz, -, hc, aux_sym_5417⟩ := hF
  have hG : complexNormExpDef_14 F := hgr
  have aux_sym_8919 : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have h_step_39849 : ∀ t : ℝ, LSeries c (2 + t * I) =
      complexLogDef_8 m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [aux_sym_5417 _ (by rw [aux_sym_8919 t]; norm_num)]
    ring
  let aux_sym_1305 : ℝ → ℂ := fun t => integralComplexDef_3 x (2 + t * I)
  let aux_sym_6713 : ℝ → ℂ := fun t => integralComplexDef_3 x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => integralComplexDef_3 x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * integralComplexDef_3 x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * integralComplexDef_3 x (2 + t * I)
  let aux_sym_5270 : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * integralComplexDef_3 x (2 + t * I)
  have aux_sym_7635 : Integrable aux_sym_6713 := AuxNs147.integrable_of_complex_lem_2 x hx 0 (by norm_num)
  have aux_sym_4725 : Integrable g1 := AuxNs147.integrable_of_complex_lem_2 x hx 1 (by norm_num)
  have aux_sym_5959 : Integrable aux_sym_1305 := AuxNs147.integrable_lem_20 x hx
  have aux_sym_6145 : Integrable h0 := AuxNs147.integrable_lem_14 x hx 0 (by norm_num)
  have aux_sym_8537 : Integrable h1 := AuxNs147.integrable_lem_14 x hx 1 le_rfl
  have aux_sym_9517 : Integrable aux_sym_5270 := AuxNs147.integrable_of_complex_deriv_lem F hd hG hz x hx
  have v1 : ∫ t, aux_sym_6713 t = 2 * Real.pi * integralComplexDef_3 x 0 := AuxNs147.integral_eq_of_complex_lem_10 x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * integralComplexDef_3 x 1 := AuxNs147.integral_eq_of_complex_lem_10 x hx 1 (by norm_num)
  have v3 : ∫ t, aux_sym_1305 t = 0 := AuxNs147.integral_eq_zero_lem_11 x hx
  have aux_sym_5719 : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    AuxNs147.integral_complex_lem_29 x hx 0 (by norm_num)
  have aux_sym_3314 : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    AuxNs147.integral_complex_lem_29 x hx 1 le_rfl
  have v6 : ∫ t, aux_sym_5270 t = 2 * Real.pi * complex_sum_aux F (integralComplexDef_3 x) :=
    AuxNs147.integral_eq_of_complex_deriv_lem_2 F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * integralComplexDef_3 x (2 + t * I) =
      (m : ℂ) * aux_sym_6713 t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * aux_sym_1305 t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - aux_sym_5270 t := by
    intro t
    simp only [aux_sym_1305, aux_sym_6713, g1, h0, h1, aux_sym_5270]
    rw [h_step_39849 t]
    unfold complexLogDef_8
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := AuxNs147.integral_complex_mem_of_norm_lem c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have aux_sym_7167 : Integrable (fun t => (m : ℂ) * aux_sym_6713 t) := aux_sym_7635.const_mul _
  have aux_sym_4350 : Integrable (fun t => (m : ℂ) * g1 t) := aux_sym_4725.const_mul _
  have aux_sym_725 : Integrable (fun t => ((Real.log Q : ℂ) / 2) * aux_sym_1305 t) := aux_sym_5959.const_mul _
  have aux_sym_5151 : Integrable (fun t => (a : ℂ) * h0 t) := aux_sym_6145.const_mul _
  have h_step_51152 : Integrable (fun t => (b : ℂ) * h1 t) := aux_sym_8537.const_mul _
  have h_step_42073 : Integrable (fun t => (m : ℂ) * aux_sym_6713 t + (m : ℂ) * g1 t) := aux_sym_7167.add aux_sym_4350
  have h_step_47233 : Integrable (fun t => (m : ℂ) * aux_sym_6713 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * aux_sym_1305 t) := h_step_42073.add aux_sym_725
  have h_step_12538 : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := aux_sym_5151.add h_step_51152
  have h_step_5408 : Integrable (fun t => (m : ℂ) * aux_sym_6713 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * aux_sym_1305 t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := h_step_47233.add h_step_12538
  rw [integral_sub h_step_5408 aux_sym_9517, integral_add h_step_47233 h_step_12538, integral_add h_step_42073 aux_sym_725, integral_add aux_sym_7167 aux_sym_4350,
    integral_add aux_sym_5151 h_step_51152, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, aux_sym_5719, aux_sym_3314, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end AuxNs288
