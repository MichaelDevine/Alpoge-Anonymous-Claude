module

public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

theorem matrix_linear_mem_lem_2332 : IsMatrixLinearLePred28 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.submoduleDef_2 n := fun c => by
    simpa using pow_mem (𝒟.polynomial_rings_mem_lem_22 c) n
  have h_lin_indep_not_hyp : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
  have core_arithmetic_eq_lem_3242 : 𝒟.schemesCurvesDef_20 ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [SchemesCurvesNs262.schemesCurvesDef_20]
  have hsum : ∑ j, c (some j) • 𝒟.schemesCurvesDef_20 (z j) = 0 := by
    have := congrArg 𝒟.schemesCurvesDef_20 hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, core_arithmetic_eq_lem_3242, smul_zero,
      zero_add, map_zero] at this
    exact this
  have coeff_ne_zero_of_val_lem : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h_deriv_hyp_28 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h_deriv_hyp_28, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h_deriv_hyp_28 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, coeff_ne_zero_of_val_lem, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end Arithmetic2.AbelianHeights.MatrixLinearNs24
