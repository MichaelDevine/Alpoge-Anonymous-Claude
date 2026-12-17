import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

open IntermediateField

theorem aux_decl_974 : auxDef_4096 := by
  intro c hR L Ω _ _ _ t hb b a ha
  have hfin : FiniteDimensional L⟮t⟯ (IntermediateField.adjoin L⟮t⟯ {a}) :=
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral
  let N : AuxNs345 L t := ⟨IntermediateField.adjoin L⟮t⟯ {a}, hfin⟩
  obtain ⟨h_step_30410, π, -, -, h_step_26621⟩ := hR L Ω t hb N
  have hmem : ∀ x ∈ L⟮t⟯, x ∈ N.1 := fun x hx => N.1.algebraMap_mem ⟨x, hx⟩
  have h_step_10498 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.aux_sym_303 N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.aux_sym_303 N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ x ∈ N.1, aux_sym_6360 (b.1 x) = 0 := fun x hx => by
      rw [show x = ((⟨x, hx⟩ : N.1) : Ω) from rfl, h_step_26621 b ⟨x, hx⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t h_step_10498] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 :=
        N.1.sub_mem h_step_10498 (hmem _ (IntermediateField.algebraMap_mem L⟮t⟯ c'))
      rw [hz _ hm] at hc'; norm_num at hc'
  have := h_step_30410
  let a' : N.1 := ⟨a, IntermediateField.mem_adjoin_simple_self L⟮t⟯ a⟩
  have hlg : 0 ≤ aux_sym_6360 (b.1 a) := by
    unfold aux_sym_6360
    exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (by exact_mod_cast ha))
  have aux_sym_1561 : (π b).aux_decl_218 0 a' := by
    right
    have h := h_step_26621 b a'
    change aux_sym_6360 (b.1 a) = _ at h
    rw [h] at hlg
    exact_mod_cast nonneg_of_mul_nonneg_left hlg hpos
  have h1 := c.aux_sym_7926 L N.1 (π b) a' aux_sym_1561
  refine ⟨(π b).val a', ?_⟩
  have hcoe : a - algebraMap L Ω ((π b).val a') = ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω) := rfl
  rw [hcoe]
  rcases h1 with h0 | h1
  · rw [h0]; simp
  · have h := h_step_26621 b (a' - algebraMap L N.1 ((π b).val a'))
    have hl : 0 < aux_sym_6360 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) := by
      rw [h]
      have : (1 : ℝ) ≤ ((π b).aux_sym_61 (a' - algebraMap L N.1 ((π b).val a')) : ℝ) := by exact_mod_cast h1
      nlinarith
    by_contra hn
    rw [not_lt] at hn
    have : aux_sym_6360 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) ≤ 0 := by
      unfold aux_sym_6360
      exact neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast hn))
    linarith

end aux_sym_5167.AuxNs6291
