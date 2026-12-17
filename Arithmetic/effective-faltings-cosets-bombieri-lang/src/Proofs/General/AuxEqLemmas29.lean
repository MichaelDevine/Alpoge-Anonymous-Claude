module

public import Proofs.Weierstrass.WeierstrassDetPrime

@[expose] public section

namespace AuxNs3019

private lemma aux_eq_lem_5820 (A B u : ℤ) :
    aux_sym_2112 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * aux_sym_2112 A B := by
  unfold aux_sym_2112
  ring

theorem aux_lem_10366 : auxDef_10941 := by
  intro N h_step_18817 h_step_21885 h_step_38945 A B hD P hP
  obtain ⟨A', B', u, hu, h_step_34850, rfl, rfl⟩ := h_step_21885 A B hD
  have hD' : aux_sym_2112 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [aux_eq_lem_5820, h, mul_zero]
  obtain ⟨e⟩ := h_step_18817 A' B' u hu hD'
  have h_step_12883 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have aux_sym_7634 : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, h_step_12883]
    exact addOrderOf_pos_iff.mpr hP
  rw [← h_step_12883]
  exact h_step_38945 A' B' hD' h_step_34850 (e.symm P) aux_sym_7634

end AuxNs3019
