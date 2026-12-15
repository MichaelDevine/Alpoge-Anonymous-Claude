import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs

theorem core_arithmetic_eq_lem_18706 : IsWittSubspaceEqPred626 := by
  intro g r ε B h_measurable_hyp_88 F E _ _ _ _ _ hr A S h_mem_hyp_2010 h_step_hyp_26672 m hm
  obtain ⟨χ', -, hle⟩ := h_measurable_hyp_88 F E hr A Fin.elim0 S h_mem_hyp_2010 (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, h_mem_hyp_2074, hsmooth⟩ := h_step_hyp_26672 w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, h_mem_hyp_2074, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, h_mem_hyp_2074⟩, h0, h_sum_hyp_258⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using h_mem_hyp_2074⟩, h0, h_sum_hyp_258⟩
  · obtain ⟨⟨hneg, h_mem_hyp_2074⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using h_mem_hyp_2074⟩, h0, hint⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
