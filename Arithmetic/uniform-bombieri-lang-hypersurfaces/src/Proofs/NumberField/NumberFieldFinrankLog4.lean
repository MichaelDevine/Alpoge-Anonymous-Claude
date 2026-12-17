module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3769
open NumberField Module TopologicalSpace AuxNs4790

theorem aux_lem_17099 (h : numberFieldFinrankLogDef_119) : numberFieldFinrankFinsetDef_27 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, aux_sym_5944, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, aux_sym_5944, fun F _ _ _ S h_step_55577 aux_sym_7133 aux_sym_966 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H h_step_55577 aux_sym_966 (fun _ => aux_sym_7133) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.aux_sym_4393) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => aux_sym_7133 F P w - aux_sym_9762.aux_sym_4393 w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end aux_sym_5167.AuxNs416.AuxNs3769
