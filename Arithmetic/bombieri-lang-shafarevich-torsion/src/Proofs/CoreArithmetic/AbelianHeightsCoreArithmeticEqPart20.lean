module
public import Proofs.CoreArithmetic.AbelianHeightsPolyCoeffNat

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Filter Topology

theorem core_arithmetic_eq_lem_14670 : IsCoreArithmeticEqPred748 := by
  intro h_step_hyp_44924 h_eq_hyp_9768 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := h_step_hyp_44924 B A ι hι h hh
  obtain ⟨y, h_step_hyp_306, hy⟩ := h_eq_hyp_9768 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (h_step_hyp_306 n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end Arithmetic2.AbelianHeights
