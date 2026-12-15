import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField

theorem artin_galois_eq_lem_10484 : IsArtinGaloisEqPred1208 := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨h_mem_hyp_2336, π, -, -, h_step_hyp_30152⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have h_eq_hyp_1834 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.tensor_liouville_prop_lem_2 N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.tensor_liouville_prop_lem_2 N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, matrixLinearDef_900 (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, h_step_hyp_30152 b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t h_eq_hyp_1834] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem h_eq_hyp_1834 (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).nat_deg_exists_lem ⟨a, ha⟩, h_step_hyp_30152 b ⟨a, ha⟩⟩⟩
  have := h_mem_hyp_2336
  obtain ⟨z, hz⟩ := c.val_fld_3306 L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [h_step_hyp_30152 b z, hz]
  simp

end Arithmetic2.CoreArithmeticNs3662
