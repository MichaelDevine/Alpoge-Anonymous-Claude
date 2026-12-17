module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureNnreal17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249

theorem eq_of_nnreal_lem_184 {p : ℕ} (h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (h_step_45508 : η ≤ 1 / 5) (hl : 2 ≤ l) (aux_sym_2101 : 2 * l ≤ p) {h_step_14459 : ℝ → ℝ≥0}
    (aux_sym_10106 : ∀ μ ∈ Set.Ico 1 (p : ℝ), h_step_14459 μ - aux_sym_1256.aux_sym_153 η l = aux_sym_1256.aux_sym_18 η l μ) (μ : ℝ) :
    aux_sym_23 p h_step_14459 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * auxDef_12793 η (μ / l)).toNNReal := by
  have h_step_17229 : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : aux_sym_23 p h_step_14459 μ = h_step_14459 μ := by
      unfold aux_sym_23
      rw [h_step_41930, Set.indicator_of_mem hμ]
    rw [hc]
    have h := aux_sym_10106 μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, aux_sym_1256.aux_sym_153] at hr
    rw [aux_eq_lem_2779 hη h_step_17229 μ, Real.coe_toNNReal _ (mul_nonneg h_step_17229.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ h_step_17229.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (aux_le_lem_8856 hη _))]
    have e : (h_step_14459 μ : ℝ) / l - (2 - η / 2) = ((h_step_14459 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((h_step_14459 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((h_step_14459 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right h_step_17229.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : aux_sym_23 p h_step_14459 μ = 0 := by
      unfold aux_sym_23
      rw [h_step_41930, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : auxDef_12793 η (μ / l) = 0 := by
      apply aux_eq_zero_lem_530
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ h_step_17229]
        nlinarith
      · right
        rw [le_div_iff₀ h_step_17229]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end aux_sym_9833
