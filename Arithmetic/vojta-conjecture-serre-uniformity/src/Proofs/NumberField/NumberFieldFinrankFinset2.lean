module
public import Proofs.NumberField.NumberFieldFinsetSumEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3769
open NumberField Module TopologicalSpace AuxNs4790

theorem aux_lem_18696 (hW : numberFieldDef_145) (hU : AuxNs965) (hS : AuxNs4785)
    (h : numberFieldFinrankFinsetDef_19) : numberFieldFinrankFinsetDef_30 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_step_50784, h_step_12352⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, aux_sym_5944, h_step_29434, aux_sym_8274⟩ := aux_le_lem_801 hU D Z₀ h_step_50784
  refine ⟨Z, aux_sym_5944, fun S h_step_55577 aux_sym_7133 aux_sym_966 h_step_10913 h_step_54600 h_step_22731 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h_step_12352 h_step_55577 aux_sym_966 (fun _ => aux_sym_7133) h_step_10913 h_step_22731 (fun _ => h_step_54600)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have h_step_49761 : P.pt ∉ D.aux_decl_382 := fun hx => hP (aux_sym_8274 hx)
  obtain ⟨T, hTS, hT⟩ := finset_sum_eq_lem_62 (hW k V D aux_sym_7133 h_step_54600 F P h_step_49761)
    (fun w : aux_sym_9762 F => ∃ v ∈ S, w.auxDef_100 v)
  have key := hC₀ F hF P (fun hx => hP (h_step_29434 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => aux_sym_7133 F P w - w.aux_sym_4393), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.aux_sym_4393) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have h_step_30614 : aux_sym_7133.sumDef_4 P S = (∑ w ∈ T, aux_sym_7133 F P w) / finrank k F := by
    rw [AuxNs5602.sumDef_4, hT]
  rw [h_step_30614]
  linarith

end aux_sym_5167.AuxNs416.AuxNs3769
