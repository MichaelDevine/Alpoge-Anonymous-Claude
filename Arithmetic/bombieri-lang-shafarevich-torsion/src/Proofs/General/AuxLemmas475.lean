module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_2285 : auxDef_11644 := by
  intro aux_sym_8683 hdesc g
  obtain ⟨M₀, h_step_7816, h⟩ := aux_sym_8683 g
  refine ⟨M₀, h_step_7816, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, aux_sym_8526, z, h_step_37778, h_step_52757⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', h_step_49704, h_step_31197, hA', hB', h_step_16967, h_step_33998⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB aux_sym_8526 z h_step_37778 h_step_52757
  exact ⟨A', B', d, e, h_step_49704, h_step_31197, hA', hB', h_step_16967, z, h_step_33998, h_step_52757⟩

end aux_sym_5167.aux_sym_6953
