module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_1642 : IsPolynomialRingsLtPred136 := by
  intro log_height_finrank_le_lem_62 hdesc g
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := log_height_finrank_le_lem_62 g
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, coreArithmeticDef_2274, z, h_step_hyp_42790, h_step_hyp_59616⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', h_step_hyp_56142, h_inj_hyp_182, hA', hB', h_eq_hyp_2952, h_step_hyp_38506⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB coreArithmeticDef_2274 z h_step_hyp_42790 h_step_hyp_59616
  exact ⟨A', B', d, e, h_step_hyp_56142, h_inj_hyp_182, hA', hB', h_eq_hyp_2952, z, h_step_hyp_38506, h_step_hyp_59616⟩

end Arithmetic2.AbelianHeights
