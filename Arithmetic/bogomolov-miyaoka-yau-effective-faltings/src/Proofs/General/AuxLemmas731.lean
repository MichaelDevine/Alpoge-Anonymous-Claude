module

public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

theorem aux_lem_6649 : auxDef_4266 := by
  intro _ h_step_32674 h_step_8850 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := h_step_32674 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := h_step_8850 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end aux_sym_5167.V.aux_sym_956
