module

public import Proofs.AbelianHeights.CorollariesLogNormAbs

@[expose] public section

namespace Corollaries

private lemma core_arithmetic_eq_lem_9072 (A B u : ℤ) :
    wittSubspaceDef_222 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * wittSubspaceDef_222 A B := by
  unfold wittSubspaceDef_222
  ring

theorem core_arithmetic_eq_lem_8042 : IsAbelianHeightsEqPred904 := by
  intro N h_step_hyp_21286 h_step_hyp_24732 h_step_hyp_44092 A B hD P hP
  obtain ⟨A', B', u, hu, h_step_hyp_39444, rfl, rfl⟩ := h_step_hyp_24732 A B hD
  have hD' : wittSubspaceDef_222 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [core_arithmetic_eq_lem_9072, h, mul_zero]
  obtain ⟨e⟩ := h_step_hyp_21286 A' B' u hu hD'
  have h_eq_hyp_2228 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have cardDef_78 : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, h_eq_hyp_2228]
    exact addOrderOf_pos_iff.mpr hP
  rw [← h_eq_hyp_2228]
  exact h_step_hyp_44092 A' B' hD' h_step_hyp_39444 (e.symm P) cardDef_78

end Corollaries
