module
public import Proofs.Measure.MeasurableMeasureIntegrable176

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249

def auxDef_12793 (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem aux_le_lem_8856 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ auxDef_12793 η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem aux_le_lem_5314 {η : ℝ} (hη : 0 < η) (x : ℝ) : auxDef_12793 η x ≤ 1 / 2 := by
  unfold auxDef_12793
  rw [div_le_iff₀ hη]
  have h1 := min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2)
  have h2 := min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)
  apply max_le <;> linarith

theorem aux_eq_zero_lem_530 {η x : ℝ} (h : x ≤ 1 - η / 4 ∨ 1 + η / 2 ≤ x) : auxDef_12793 η x = 0 := by
  unfold auxDef_12793
  have : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_right this, zero_div]

theorem aux_eq_lem_2779 {η l : ℝ} (hη : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (aux_sym_1256.aux_sym_18 η l μ : ℝ) = η * l * auxDef_12793 η (μ / l) := by
  unfold aux_sym_1256.aux_sym_18 auxDef_12793 aux_sym_1256.aux_sym_231 aux_sym_1256.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have aux_sym_7858 : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [aux_sym_7858]
  field_simp

theorem aux_subset_lem_146 {η l : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) :
    aux_sym_1256.aux_sym_3054 η l ⊆ Set.Icc (l / 2) (2 * l) := by
  intro μ hμ
  simp only [aux_sym_1256.aux_sym_3054, aux_sym_1256.lo, aux_sym_1256.aux_sym_231, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

end aux_sym_9833
