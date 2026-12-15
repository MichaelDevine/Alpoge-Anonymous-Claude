module
public import Proofs.CoreArithmetic.CoreArithmeticNs2212SumMemSupp

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
open NumberField Module TopologicalSpace SchemesCurvesPointsNs

theorem core_arithmetic_prop_lem_2216 (hW : SuppStruct16) (hU : SchemesCurvesNs120) (hS : WittSubspaceNs834)
    (h : CoreArithmeticStruct320) : FinrankStruct140 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_le_hyp_14048, h_prod_mem_hyp_4⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_33430, val_fld_5042⟩ := core_arithmetic_ne_lem_24 hU D Z₀ h_le_hyp_14048
  refine ⟨Z, IsConvexMeasureExistsPred82, fun S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 h_eq_hyp_1922 h_le_hyp_15032 h_step_hyp_25724 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h_prod_mem_hyp_4 h_step_hyp_62784 abelianHeightsDef_64 (fun _ => discrLogAbsDef_6) h_eq_hyp_1922 h_step_hyp_25724 (fun _ => h_le_hyp_15032)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have h_step_hyp_56208 : P.pt ∉ D.supp_eventually_lem := fun hx => hP (val_fld_5042 hx)
  obtain ⟨T, hTS, hT⟩ := sum_mem_of_supp_lem_2 (hW k V D discrLogAbsDef_6 h_le_hyp_15032 F P h_step_hyp_56208)
    (fun w : Place F => ∃ v ∈ S, w.LiesOver2 v)
  have key := hC₀ F hF P (fun hx => hP (h_step_hyp_33430 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => discrLogAbsDef_6 F P w - w.logNorm), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.logNorm) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have h_eventually_hyp_130 : discrLogAbsDef_6.IsFinrankSumExistsPred P S = (∑ w ∈ T, discrLogAbsDef_6 F P w) / finrank k F := by
    rw [SchemesCurvesNs790.IsFinrankSumExistsPred, hT]
  rw [h_eventually_hyp_130]
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
