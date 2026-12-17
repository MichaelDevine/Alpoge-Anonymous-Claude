module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

namespace AuxNs3019

private lemma aux_eq_lem_14058 (A B u : ℤ) :
    aux_sym_2112 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * aux_sym_2112 A B := by
  unfold aux_sym_2112
  ring

theorem aux_lem_22603 : auxDef_9731 := by
  intro h_step_18817 h_step_21885 h_step_38945
  obtain ⟨N, hN⟩ := h_step_38945
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, h_step_34850, rfl, rfl⟩ := h_step_21885 A B hD
  have hD' : aux_sym_2112 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [aux_eq_lem_14058, h, mul_zero]
  obtain ⟨e⟩ := h_step_18817 A' B' u hu hD'
  have h_step_12883 := e.symm.addOrderOf_eq P
  rw [← h_step_12883]
  exact hN A' B' hD' h_step_34850 _ (addOrderOf_pos_iff.mp (h_step_12883 ▸ hP.addOrderOf_pos))

end AuxNs3019
