module

public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

theorem aux_lem_27473 : auxDef_3066 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.aux_decl_58 n := fun c => by
    simpa using pow_mem (𝒟.aux_sym_622 c) n
  have h_step_32633 : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  have aux_sym_1538 : 𝒟.linearMapDef_2 ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [aux_sym_2482.linearMapDef_2]
  have hsum : ∑ j, c (some j) • 𝒟.linearMapDef_2 (z j) = 0 := by
    have := congrArg 𝒟.linearMapDef_2 hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, aux_sym_1538, smul_zero,
      zero_add, map_zero] at this
    exact this
  have aux_sym_8036 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h_step_51736 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h_step_51736, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h_step_51736 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, aux_sym_8036, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end aux_sym_5167.aux_sym_6953.AuxNs60
