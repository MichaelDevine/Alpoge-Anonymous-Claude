import Proofs.IntermediateField.IntermediateFieldSubmoduleIdeal2

noncomputable section

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_5915 {Y : AuxNs400 k K} (aux_sym_10635 : ∀ b, Ideal (Y.aux_sym_7565 b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.aux_sym_7565 b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (aux_sym_5952 : ∀ b, aux_sym_10635 b = Ideal.span (Set.range (a b))) (aux_sym_8036 : ∃ l, g l ≠ 0) :
    ∃ G : AuxNs6542 Y, ∀ b, aux_sym_10635 b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have h_step_50788 : S.Nonempty := by
    obtain ⟨l, hl⟩ := aux_sym_8036
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h_step_50788)
  set f := S.orderEmbOfFin hR' with hf
  have aux_sym_3593 : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := aux_sym_3593 i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [aux_sym_5952 b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have h_step_34078 : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := h_step_34078
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end aux_sym_5167.AuxNs5459.AuxNs4539
