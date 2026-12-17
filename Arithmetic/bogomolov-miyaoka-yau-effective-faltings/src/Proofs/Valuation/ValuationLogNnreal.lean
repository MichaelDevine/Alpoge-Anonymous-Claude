import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

open scoped NNReal

theorem aux_lem_27018 : auxDef_11914 := by
  classical
  intro hC aux_sym_4697 hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', h_step_48180, -⟩ := aux_sym_4697 L Ω t hb N {a}
  have haN : a ∈ N'.1 := h_step_48180 a (Finset.mem_singleton_self a)
  obtain ⟨h_step_25907, π, hsurj, h_step_44515, h_step_26621⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.fld_2726 L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := h_step_26621 b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have aux_sym_8036 : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have aux_sym_5417 : Real.log (b.1 a : ℝ) = 0 := by
        simpa [aux_sym_6360] using hlg
      rcases Real.log_eq_zero.1 aux_sym_5417 with h | h | h
      · exact absurd h aux_sym_8036
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (h_step_44515 b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end aux_sym_5167.AuxNs6291
