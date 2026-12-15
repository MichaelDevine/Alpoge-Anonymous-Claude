module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

namespace Corollaries

private lemma core_arithmetic_eq_lem_21826 (A B u : ℤ) :
    wittSubspaceDef_222 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * wittSubspaceDef_222 A B := by
  unfold wittSubspaceDef_222
  ring

theorem core_arithmetic_eq_lem_17454 : IsWittSubspaceEqPred1094 := by
  intro h_step_hyp_21286 h_step_hyp_24732 h_step_hyp_44092
  obtain ⟨N, hN⟩ := h_step_hyp_44092
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, h_step_hyp_39444, rfl, rfl⟩ := h_step_hyp_24732 A B hD
  have hD' : wittSubspaceDef_222 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [core_arithmetic_eq_lem_21826, h, mul_zero]
  obtain ⟨e⟩ := h_step_hyp_21286 A' B' u hu hD'
  have h_eq_hyp_2228 := e.symm.addOrderOf_eq P
  rw [← h_eq_hyp_2228]
  exact hN A' B' hD' h_step_hyp_39444 _ (addOrderOf_pos_iff.mp (h_eq_hyp_2228 ▸ hP.addOrderOf_pos))

end Corollaries
