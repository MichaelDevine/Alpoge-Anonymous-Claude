module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
open NumberField Module TopologicalSpace SchemesCurvesPointsNs

theorem core_arithmetic_eq_lem_13216 (h : CoreArithmeticStruct510) : SumStruct140 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, IsConvexMeasureExistsPred82, fun F _ _ _ S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H h_step_hyp_62784 abelianHeightsDef_64 (fun _ => discrLogAbsDef_6) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.logNorm) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => discrLogAbsDef_6 F P w - Place.logNorm w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
