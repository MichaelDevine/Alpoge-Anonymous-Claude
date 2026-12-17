import Mathlib

open MeasureTheory
open scoped ENNReal

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6734.MeasurableMeasureNs93

theorem integral_exp_le_of_measurable_lem {α : Type*} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    {L : α → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hfin : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≠ ⊤) :
    ENNReal.ofReal (Real.exp (∫⁻ x, ENNReal.ofReal (L x) ∂μ).toReal) ≤
      1 + ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ := by
  set I := ∫⁻ x, ENNReal.ofReal (L x) ∂μ with hI
  set t := I.toReal with ht
  have aux_sym_9449 : 0 ≤ t := ENNReal.toReal_nonneg
  have aux_sym_4200 : 0 < Real.exp t := Real.exp_pos t
  have aux_sym_2202 : ∀ x, ENNReal.ofReal (Real.exp t - 1) + ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (L x) ≤
      ENNReal.ofReal (Real.exp (L x) - 1) + ENNReal.ofReal (Real.exp t * t) := by
    intro x
    have h1 : Real.exp t * (L x - t + 1) ≤ Real.exp (L x) := by
      have := Real.add_one_le_exp (L x - t)
      calc Real.exp t * (L x - t + 1) ≤ Real.exp t * Real.exp (L x - t) := by gcongr
        _ = Real.exp (L x) := by rw [← Real.exp_add]; ring_nf
    have e1 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp aux_sym_9449)
    have e2 : 0 ≤ Real.exp (L x) - 1 := sub_nonneg.mpr (Real.one_le_exp (h0 x))
    rw [← ENNReal.ofReal_mul aux_sym_4200.le, ← ENNReal.ofReal_add e1 (mul_nonneg aux_sym_4200.le (h0 x)),
      ← ENNReal.ofReal_add e2 (mul_nonneg aux_sym_4200.le aux_sym_9449)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [h1]
  have hint := lintegral_mono (μ := μ) aux_sym_2202
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul _ (hL.ennreal_ofReal), lintegral_add_right _ measurable_const,
    lintegral_const] at hint
  set X := ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ with hX
  by_cases h_step_22204 : X = ⊤
  · simp [h_step_22204]
  have h_step_50744 : μ Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have h_step_37784 : (μ Set.univ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have h_step_38824 := ENNReal.toReal_mono (by finiteness) hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal aux_sym_4200.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_exp aux_sym_9449)),
    ENNReal.toReal_ofReal (mul_nonneg aux_sym_4200.le aux_sym_9449)] at h_step_38824
  have h_step_2030 : Real.exp t * (1 - t) ≤ 1 := by
    have := Real.add_one_le_exp (-t)
    calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [← ENNReal.ofReal_toReal h_step_22204, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← ht] at h_step_38824
  nlinarith [mul_nonneg (sub_nonneg.mpr h_step_37784) (by nlinarith [h_step_2030] : (0:ℝ) ≤ Real.exp t * t - (Real.exp t - 1))]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6734.MeasurableMeasureNs93
