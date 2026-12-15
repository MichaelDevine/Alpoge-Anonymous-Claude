module
public import Proofs.WittSubspace.Subspace2FinPlaceLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem combinatorics_graph_exists_lem_484 : CardSumStruct14 := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨h_nonempty_hyp_8, h_eq_hyp_6832, h_sum_hyp_322⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, h_eq_hyp_6832, h_sum_hyp_322, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := h_nonempty_hyp_8.card_pos; omega)
    rw [Finset.sum_singleton] at h_sum_hyp_322
    exact h_eq_hyp_6832 i (Finset.mem_singleton_self i) h_sum_hyp_322
  · intro J matrix_eq_zero_lem_168 h_ideal_ne_zero_hyp h_sum_mem_hyp_164
    have hJP : P J := ⟨h_ideal_ne_zero_hyp, fun i hi => h_eq_hyp_6832 i (matrix_eq_zero_lem_168.subset hi), h_sum_mem_hyp_164⟩
    have h₁ := artin_galois_exists_of_submodule_matrix_lem J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card matrix_eq_zero_lem_168
    omega

end Arithmetic2.Roth.Subspace2
