module
public import Proofs.PolynomialRings.AbelianHeightsMatrixExistsPred48

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_16820 : IsPolynomialRingsEqPred778 := by
  intro h_step_hyp_53372 g
  refine ⟨2, two_pos, fun M hM polynomialRingsDef_310 τ hτ h_step_hyp_56286 => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    h_step_hyp_53372 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM polynomialRingsDef_310 hτ
  exact hc' (congrFun h_step_hyp_56286 c')

end Arithmetic2.AbelianHeights
