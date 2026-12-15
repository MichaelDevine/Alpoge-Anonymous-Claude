module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

theorem core_arithmetic_eq_lem_7296 : IsDiffOnDiffNormLePred4 := by
  intro f R B k hR hf hB
  have polynomial_rings_eq_lem_148 : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR polynomial_rings_eq_lem_148
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
