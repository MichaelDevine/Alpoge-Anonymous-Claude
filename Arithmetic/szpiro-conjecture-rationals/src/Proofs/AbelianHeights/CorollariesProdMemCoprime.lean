module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart112

@[expose] public section

namespace Corollaries

private theorem prod_mem_of_coprime_lem_6 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : abelianHeightsDef_422 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold abelianHeightsDef_422 prodDef_90
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have matrix_linear_le_lem_796 : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' matrix_linear_le_lem_796
  simp [hnot]

theorem abelian_heights_le_lem_726 : IsCoreArithmeticEqPred1380 := by
  intro h_step_hyp_44924 K hK h_step_hyp_11966 W p hΔ hcop hN hp h_le_hyp_10920
  have h_diff_on_diff_eventually_hyp : 3 ^ 350 * K ^ 7 ≤ abelianHeightsDef_422 W := by
    rwa [prod_mem_of_coprime_lem_6 W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, h_step_hyp_49662⟩ := h_step_hyp_44924.2 K hK h_step_hyp_11966 W p hΔ hcop h_diff_on_diff_eventually_hyp hp h_le_hyp_10920
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := h_step_hyp_49662 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end Corollaries
