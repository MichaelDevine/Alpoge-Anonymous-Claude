import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem finrank_eq_lem_5 (hN : algHomDef_188) (hI : auxDef_4706) (hC : algHomDef_173) {k F : Type} [Field k] [Field F]
    [Algebra k F] [AuxNs699 k F] : Module.finrank k (aux_sym_2217 k (0 : AuxNs84 k F)) = 1 := by
  have h : aux_sym_2217 k (0 : AuxNs84 k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := alg_hom_mem_lem_73 hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem aux_lem_10473 : auxDef_8426 := by
  intro h_step_10213 hN hI hL hC k F _ _ _ _ Φ
  have h0 := h_step_10213 k F Φ 0
  have hK := h_step_10213 k F Φ Φ.K
  rw [sub_zero, finrank_eq_lem_5 hN hI hC] at h0
  rw [sub_self, finrank_eq_lem_5 hN hI hC] at hK
  have hd : (0 : AuxNs84 k F).aux_sym_377 = 0 := by unfold AuxNs84.aux_sym_377; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end aux_sym_5167.AuxNs6291
