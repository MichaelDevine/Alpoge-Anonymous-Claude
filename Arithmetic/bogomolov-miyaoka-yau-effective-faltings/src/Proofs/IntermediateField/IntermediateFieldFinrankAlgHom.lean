import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_15615 : auxDef_2965 := by
  intro hB hM hC k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    convert Set.finite_empty
    ext P
    simp [hC k F P c hc]
  push_neg at hcst
  have h_step_54293 : ∀ b : F, (∀ c : k, b ≠ algebraMap k F c) → {P : aux_sym_9762 k F | 0 < P.aux_sym_61 b}.Finite := by
    intro b hb
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin k {b}) F + 1)
    have h1 := hB k F b S hb
    have h2 : (S.card : ℤ) ≤ ∑ P ∈ S, max 0 (P.aux_sym_61 b) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro P h_step_32314
      have := hS h_step_32314
      simp only [Set.mem_setOf_eq] at this
      push_cast
      omega
    rw [hcard] at h2
    push_cast at h2
    omega
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have ha0 : a ≠ 0 := ha
  apply ((h_step_54293 a hcst).union (h_step_54293 a⁻¹ hinv)).subset
  intro P hP
  simp only [Set.mem_setOf_eq, Set.mem_union] at hP ⊢
  rw [P.aux_eq_lem_15486 hM ha0]
  omega

end aux_sym_5167.AuxNs6291
