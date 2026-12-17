module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace aux_sym_4249

private def aux_sym_23 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem aux_eq_lem_11924 (s : ℝ) :
    aux_sym_23 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b; simp only [aux_sym_23, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; grind
private theorem indicator_eq_lem_6 (s b : ℝ) :
    |aux_sym_23 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [aux_sym_23, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; split_ifs <;> norm_num <;> grind
private theorem integrable_indicator_lem_6 (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := by
  exact continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem integrable_indicator_lem_8 (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) := by
  exact (continuous_one.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo
private theorem integral_eq_lem_36 (s : ℝ) : ∫ b, aux_sym_23 s b = s := by
  rw [aux_eq_lem_11924, integral_sub (integrable_indicator_lem_6 0 s) (integrable_indicator_lem_8 s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub, max_zero_sub_eq_self]
private theorem integral_eq_lem_90 (s : ℝ) : ∫ b, |aux_sym_23 s b| = |s| := by
  simp only [indicator_eq_lem_6]
  rw [integral_add (integrable_indicator_lem_6 0 s) (integrable_indicator_lem_8 s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_lem_31 (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => aux_sym_23 (X q.1) q.2) (μ.prod volume) := by
  have hm : Measurable fun q : Ω × ℝ => aux_sym_23 (X q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hX.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · show Integrable (aux_sym_23 (X ω)); rw [aux_eq_lem_11924]; exact (integrable_indicator_lem_6 _ _).sub (integrable_indicator_lem_8 _ _)
  · simpa only [Real.norm_eq_abs, integral_eq_lem_90] using int.abs
private theorem integral_le_of_measurable_lem_4 (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, aux_sym_23 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have h1 : Integrable (fun ω => if b ≤ X ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).congr (.of_forall fun ω => by simp [indicator_apply])
  simp only [aux_sym_23, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_indicator_one hm]
  simp [indicator_apply]
theorem integrable_le_of_measurable_lem (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simpa only [integral_le_of_measurable_lem_4 hX] using (integrable_lem_31 hX int).integral_prod_right
theorem integral_le_of_measurable_integrable_lem (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [integral_le_of_measurable_lem_4 hX]
  rw [← integral_integral_swap (f := fun ω b => aux_sym_23 (X ω) b) (integrable_lem_31 hX int)]
  simp only [integral_eq_lem_36]
end aux_sym_4249
