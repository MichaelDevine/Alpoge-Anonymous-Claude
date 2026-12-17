module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace aux_sym_10207.AuxNs205.MeasurableMeasureNs94

private theorem integrable_of_measurable_lem_7 {u v : ℝ → ℝ≥0} (hu : Measurable u) (aux_sym_6589 : Measurable v)
    (hu1 : ∀ μ, u μ ≤ 1) (hv1 : ∀ μ, v μ ≤ 1) {β₁ β₂ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hus : ∀ μ, u μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) :
    IntegrableOn (fun μ : ℝ => (u μ : ℝ) * v μ / μ) (Set.Ioi 0) := by
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  refine hW.mono' ((hu.coe_nnreal_real.mul aux_sym_6589.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  have h_step_30912 : 0 ≤ (u μ : ℝ) * v μ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h_step_30912 hμ0.le)]
  by_cases hm : μ ∈ Set.Ioc β₁ β₂
  · rw [Set.indicator_of_mem hm, ← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (by exact_mod_cast hu1 μ) (v μ).2
      (by exact_mod_cast hv1 μ)) hμ0.le
  · have h0 : u μ = 0 := by
      by_contra h; exact hm (hus μ h)
    rw [Set.indicator_of_notMem hm, h0]
    simp

theorem integral_log_le_of_measurable_lem_3 {f h : ℝ → ℝ≥0} (hf : Measurable f) (hh : Measurable h) (hf1 : ∀ μ, f μ ≤ 1)
    (h_step_23650 : ∀ μ, h μ ≤ 1) {β₁ β₂ δ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (aux_sym_6822 : ∀ μ, f μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) (h_step_7629 : ∀ μ, h μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂)
    (hd : ∀ μ, |(f μ : ℝ) - h μ| ≤ δ) :
    (∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * f μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (h μ : ℝ) * h μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * h μ / μ ≤ δ ^ 2 * Real.log (β₂ / β₁) := by
  have h_step_6493 : 0 < β₂ := lt_of_lt_of_le hβ hβ'
  have aux_sym_7635 := integrable_of_measurable_lem_7 hf hf hf1 hf1 hβ hβ' aux_sym_6822
  have aux_sym_4725 := integrable_of_measurable_lem_7 hh hh h_step_23650 h_step_23650 hβ hβ' h_step_7629
  have aux_sym_5959 := integrable_of_measurable_lem_7 hf hh hf1 h_step_23650 hβ hβ' aux_sym_6822
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  have aux_sym_8488 : IntegrableOn (fun μ : ℝ => (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ) (Set.Ioi 0) := aux_sym_7635.add aux_sym_4725
  have h_step_19806 : IntegrableOn (fun μ : ℝ => 2 * ((f μ : ℝ) * h μ / μ)) (Set.Ioi 0) := aux_sym_5959.const_mul 2
  rw [← integral_const_mul, ← integral_add aux_sym_7635 aux_sym_4725, ← integral_sub aux_sym_8488 h_step_19806]
  calc ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * (Set.Ioc β₁ β₂).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine setIntegral_mono_on (aux_sym_8488.sub h_step_19806) (hW.const_mul _) measurableSet_Ioi
          fun μ hμ => ?_
        have hμ0 : (0 : ℝ) < μ := hμ
        have he : (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ) =
            ((f μ : ℝ) - h μ) ^ 2 / μ := by ring
        rw [he]
        by_cases hm : μ ∈ Set.Ioc β₁ β₂
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ hμ0.le
          have := hd μ
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · have h0 : f μ = 0 := by by_contra h'; exact hm (aux_sym_6822 μ h')
          have h_step_51736 : h μ = 0 := by by_contra h'; exact hm (h_step_7629 μ h')
          rw [Set.indicator_of_notMem hm, h0, h_step_51736]
          simp
    _ = δ ^ 2 * Real.log (β₂ / β₁) := by
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (show Set.Ioc β₁ β₂ ⊆ Set.Ioi 0 from fun x hx => lt_trans hβ hx.1), ← intervalIntegral.integral_of_le hβ',
          integral_inv_of_pos hβ h_step_6493]

end aux_sym_10207.AuxNs205.MeasurableMeasureNs94
