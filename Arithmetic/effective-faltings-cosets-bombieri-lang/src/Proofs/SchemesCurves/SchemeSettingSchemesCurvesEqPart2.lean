module

public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry SchemesCurvesNs610

theorem schemes_curves_eq_lem_802 : IsSchemesCurvesEqPred126 := by
  intro _ h_step_hyp_36988 h_eq_hyp_1522 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := h_step_hyp_36988 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := h_eq_hyp_1522 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end Arithmetic2.V.SchemeSetting
