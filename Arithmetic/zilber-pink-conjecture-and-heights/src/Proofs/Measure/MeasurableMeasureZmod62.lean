module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_measurable_nnreal_lem_8 {γ : ℝ → ℝ≥0} (h_step_23577 : Measurable γ) (h_step_19181 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    AuxNs5949 1 (aux_sym_8013 γ) := by
  obtain ⟨B, hB⟩ := h_step_19181
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [aux_sym_8013, h, h_step_23577]
    · simp only [aux_sym_8013, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [aux_sym_8013, h, hB μ]
    · simp [aux_sym_8013, h]
  · by_cases h : m = 0
    · simp [aux_sym_8013, h]
    · simp [aux_sym_8013, h]
  · have : m ≠ 0 := by omega
    simp [aux_sym_8013, this]

theorem AuxNs1686.eq_of_measurable_zmod_lem_3 (w : AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (h_step_23577 : Measurable γ) (h_step_19181 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 E) :
    w.aux_decl_194 P 1 (aux_sym_8013 γ) E = w.aux_sym_2265 P γ (aux_sym_1611 (P : ℕ) 0 ∘ E) := by
  unfold AuxNs1686.aux_decl_194 AuxNs1686.aux_sym_2265
  rw [dif_pos hP, Cone.aux_eq_lem_832 (w.sys P hP) (of_measurable_nnreal_lem_8 h_step_23577 h_step_19181) (by simp [aux_sym_8013]) le_rfl hE]
  simp [aux_sym_8013]

theorem AuxNs1686.eq_of_zmod_nnreal_lem_38 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : w.aux_decl_413 P n a E = w.aux_decl_194 P n (a ()) (E ()) := by
  unfold AuxNs1686.aux_decl_413
  rw [Finset.univ_unique]
  exact aux_eq_lem_1467 _ _

theorem AuxNs1686.eq_of_zmod_nnreal_lem_78 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = w.aux_decl_194 P n (a (.inl ())) (E (.inl ())) ⊞₂ w.aux_decl_194 P n (a (.inr ())) (E (.inr ())) := by
  unfold AuxNs1686.aux_decl_413
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact AuxNs2796.aux_eq_lem_14272 (by simp) _

end aux_sym_9833
