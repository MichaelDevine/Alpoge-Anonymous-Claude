module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem convex_measure_subset_lem_32 {U B : Set ℂ} (hU : IsOpen U)
    (coeff_ne_zero_of_val_lem : U.Nonempty) (hB : B.Countable) (polynomial_rings_eq_lem_148 : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have h_step_hyp_35970 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU coeff_ne_zero_of_val_lem
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU h_step_hyp_35970 ?_
  rintro x ⟨hxU, hxB⟩
  rcases polynomial_rings_eq_lem_148 hxU with h | h
  · exact absurd h hxB
  · exact h

end Corollaries
