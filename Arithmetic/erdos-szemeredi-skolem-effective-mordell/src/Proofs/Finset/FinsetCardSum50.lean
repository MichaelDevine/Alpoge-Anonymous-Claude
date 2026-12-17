module
public import Proofs.NumberField.NumberFieldPlaceFinrank40

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_32187 : finsetCardSumDef_21 := by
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
  obtain ⟨I, hI, aux_sym_2099⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨h_step_11975, h_step_39190, h_step_49266⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, h_step_39190, h_step_49266, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := h_step_11975.card_pos; omega)
    rw [Finset.sum_singleton] at h_step_49266
    exact h_step_39190 i (Finset.mem_singleton_self i) h_step_49266
  · intro J aux_sym_5952 h_step_9750 h_step_55730
    have hJP : P J := ⟨h_step_9750, fun i hi => h_step_39190 i (aux_sym_5952.subset hi), h_step_55730⟩
    have h₁ := aux_sym_2099 J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card aux_sym_5952
    omega

end aux_sym_5167.AuxNs191.AuxNs380
