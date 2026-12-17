import Proofs.NumberField.NumberFieldPlaceLaurent8

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157

theorem aux_lem_24290 : auxDef_5368 := by
  intro g r ε B h_step_38940 F E _ _ _ _ _ hr A S h_step_25907 h_step_23599 m hm
  obtain ⟨χ', -, hle⟩ := h_step_38940 F E hr A Fin.elim0 S h_step_25907 (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, h_step_26873, hsmooth⟩ := h_step_23599 w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, h_step_26873, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, h_step_26873⟩, h0, h_step_42243⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using h_step_26873⟩, h0, h_step_42243⟩
  · obtain ⟨⟨hneg, h_step_26873⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using h_step_26873⟩, h0, hint⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157
