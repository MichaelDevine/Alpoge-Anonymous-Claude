module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

theorem aux_lem_9398 : complexDerivDistDef_13 := by
  intro f R B k hR hf hB
  have aux_sym_446 : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR aux_sym_446
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end AuxNs3019.AuxNs6114.AuxNs4897
