import Proofs.Valuation.ValuationDerivationFinset5

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Equiv

theorem aux_lem_9742 : auxDef_3129 := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, aux_sym_2075⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra aux_sym_8036
    obtain ⟨σ, x, hm, hlt, aux_sym_6598⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 aux_sym_8036) hI
    rcases aux_sym_6598 with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases aux_sym_2075 with hd | hq
  · have h_step_40547 : auxDef_10555 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ auxDef_5698 D (C.S x).aux_sym_6643 u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ h_step_40547)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ h_step_40547)
  · exact hq

end aux_sym_5167.aux_sym_6426
