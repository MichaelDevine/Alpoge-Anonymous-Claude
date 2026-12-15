module
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixDerivInj

@[expose] public section

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

theorem core_arithmetic_eq_lem_25174 : IsPolynomialRingsLtPred48 := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, coreArithmeticDef_2274, z, h_step_hyp_42790, h_step_hyp_59616⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', h_step_hyp_56142, h_inj_hyp_182, hA', hB', h_eq_hyp_2952, h_step_hyp_38506⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB coreArithmeticDef_2274 z h_step_hyp_42790 h_step_hyp_59616
  exact ⟨A', B', d, e, h_step_hyp_56142, h_inj_hyp_182, hA', hB', h_eq_hyp_2952, z, h_step_hyp_38506, h_step_hyp_59616⟩

end Arithmetic2.AbelianHeights
