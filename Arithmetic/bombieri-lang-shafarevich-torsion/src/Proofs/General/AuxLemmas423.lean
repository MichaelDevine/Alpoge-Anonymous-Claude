module
public import Proofs.MvPolynomial.MvpolyMatrixDet59

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

theorem aux_lem_32611 : auxDef_3786 := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, aux_sym_8526, z, h_step_37778, h_step_52757⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', h_step_49704, h_step_31197, hA', hB', h_step_16967, h_step_33998⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB aux_sym_8526 z h_step_37778 h_step_52757
  exact ⟨A', B', d, e, h_step_49704, h_step_31197, hA', hB', h_step_16967, z, h_step_33998, h_step_52757⟩

end aux_sym_5167.aux_sym_6953
