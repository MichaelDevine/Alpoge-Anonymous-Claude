import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem AuxNs84.aux_eq_lem_12941 {k F : Type} [Field k] [Field F] [Algebra k F] (D : AuxNs84 k F) :
    D.aux_sym_377 = (-D).aux_sym_5160 - D.aux_sym_5160 := by
  unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem aux_lem_17151 : auxDef_12991 := by
  intro h_step_49761 aux_sym_5944 hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : aux_decl_448 k (algebraMap k F c) = 0 := by
      ext P
      rw [aux_sym_171 aux_sym_5944 ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : aux_decl_448 k a⁻¹ = -aux_decl_448 k a := by
    ext P
    rw [aux_sym_171 aux_sym_5944 (inv_ne_zero ha), Finsupp.neg_apply, aux_sym_171 aux_sym_5944 ha, P.aux_eq_lem_15486 hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [AuxNs84.aux_eq_lem_12941, ← hneg, (h_step_49761 k F a⁻¹ hinv).2, (h_step_49761 k F a hcst).2, hadj]
  ring

end aux_sym_5167.AuxNs6291
