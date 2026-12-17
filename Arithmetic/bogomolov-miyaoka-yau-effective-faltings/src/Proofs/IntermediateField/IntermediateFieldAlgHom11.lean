import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

open IntermediateField

theorem aux_lem_33115 : auxDef_7892 := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨h_step_30410, π, -, -, h_step_26621⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have h_step_10498 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.aux_sym_303 N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.aux_sym_303 N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, aux_sym_6360 (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, h_step_26621 b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t h_step_10498] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem h_step_10498 (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).aux_sym_61 ⟨a, ha⟩, h_step_26621 b ⟨a, ha⟩⟩⟩
  have := h_step_30410
  obtain ⟨z, hz⟩ := c.fld_1474 L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [h_step_26621 b z, hz]
  simp

end aux_sym_5167.AuxNs6291
