module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192

def aux_sym_23 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem aux_eq_lem_11924 (s : ℝ) : aux_sym_23 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [aux_sym_23, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem indicator_eq_lem_6 (s a : ℝ) : |aux_sym_23 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [aux_sym_23, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_lem (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_eq_lem_6 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_lem_31 (s : ℝ) : Integrable (aux_sym_23 s) := by
  rw [aux_eq_lem_11924]; exact (integrable_indicator_lem _ _).sub (integrable_indicator_lem _ _)

theorem integral_eq_lem_36 (s : ℝ) : ∫ a, aux_sym_23 s a = s := by
  rw [aux_eq_lem_11924, integral_sub (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6, integral_indicator_eq_lem_6, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_eq_lem_90 (s : ℝ) : ∫ a, |aux_sym_23 s a| = |s| := by
  simp only [indicator_eq_lem_6]
  rw [integral_add (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6, integral_indicator_eq_lem_6, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_of_measurable_lem_5 (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * aux_sym_23 (f q.1) q.2) (μ.prod volume) := by
  have aux_sym_8596 : Measurable fun q : Ω × ℝ => g q.1 * aux_sym_23 (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff aux_sym_8596.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (integrable_lem_31 (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, integral_eq_lem_90]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem integral_le_lem_17 (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * aux_sym_23 (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [aux_sym_23, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [aux_sym_23, h])

theorem integrable_le_lem_5 (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [integral_le_lem_17 hf hg']
  exact (integrable_of_measurable_lem_5 hf hg int).integral_prod_right

theorem integral_le_of_measurable_integrable_lem_2 (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [integral_le_lem_17 hf hg']
  rw [← integral_integral_swap (integrable_of_measurable_lem_5 hf hg int)]
  simp only [integral_const_mul, integral_eq_lem_36]
end Weighted

theorem integral_le_of_integrable_lem_5 {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end aux_sym_4249.aux_sym_6440.AuxNs4192
