module
public import Proofs.Polynomial.PolyIdealLocalization

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Filter Topology

theorem aux_lem_18982 : auxDef_3546 := by
  intro h_step_39660 h_step_55853 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := h_step_39660 B A ι hι h hh
  obtain ⟨y, h_step_241, hy⟩ := h_step_55853 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (h_step_241 n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end aux_sym_5167.aux_sym_6953
