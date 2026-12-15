module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville

private def core_arithmetic_prop_lem_2 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem abs_le_lem_1736 (s : ℝ) : core_arithmetic_prop_lem_2 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [core_arithmetic_prop_lem_2, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_abs_le_lem_2 (s b : ℝ) : |core_arithmetic_prop_lem_2 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [core_arithmetic_prop_lem_2, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_eq_lem_180 (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_integral_eq_lem_32 (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem abs_integral_eq_lem_2 (s : ℝ) : ∫ b, core_arithmetic_prop_lem_2 s b = s := by
  rw [abs_le_lem_1736, integral_sub (integrable_eq_lem_180 _ _) (integrable_integral_eq_lem_32 _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integrable_abs_integral_eq_lem_2 (s : ℝ) : ∫ b, |core_arithmetic_prop_lem_2 s b| = |s| := by
  simp only [integrable_abs_le_lem_2]
  rw [integral_add (integrable_eq_lem_180 _ _) (integrable_integral_eq_lem_32 _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_measurable_integral_eq_lem (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => core_arithmetic_prop_lem_2 (X q.1) q.2) (μ.prod volume) := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun q : Ω × ℝ => core_arithmetic_prop_lem_2 (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measurable_exp_eq_of_cont_lem_2.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [abs_le_lem_1736]
    exact (integrable_eq_lem_180 _ _).sub (integrable_integral_eq_lem_32 _ _)
  · simpa only [Real.norm_eq_abs, integrable_abs_integral_eq_lem_2] using int.abs

private theorem abs_integral_le_of_measurable_lem_4 (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, core_arithmetic_prop_lem_2 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [core_arithmetic_prop_lem_2]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem integrable_abs_le_of_measurable_lem (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [abs_integral_le_of_measurable_lem_4 hX]
  exact (integrable_measurable_integral_eq_lem hX int).integral_prod_right

theorem abs_integral_le_of_integrable_measurable_lem (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [abs_integral_le_of_measurable_lem_4 hX]
  rw [← integral_integral_swap (integrable_measurable_integral_eq_lem hX int)]
  simp only [abs_integral_eq_lem_2]

end PlacedTensorLiouville
