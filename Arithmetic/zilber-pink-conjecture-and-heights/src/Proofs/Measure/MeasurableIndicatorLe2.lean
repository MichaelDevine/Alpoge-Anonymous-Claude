module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem aux_le_lem_7582 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : aux_sym_55 j I m μ ≤ 1 := by
  unfold aux_sym_55
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem aux_lem_710 {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : AuxNs5949 n (aux_sym_55 j I) := by
  refine ⟨fun m => ?_, ⟨1, aux_le_lem_7582 j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold aux_sym_55
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold aux_sym_55
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [aux_sym_55, ite_eq_right_iff]
    intro h
    omega

theorem aux_eq_zero_lem_107 (I : Set ℝ) : aux_sym_55 0 I = 0 := by
  funext m
  simp [aux_sym_55]

end aux_sym_9833
