import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

theorem core_arithmetic_eq_lem_12344 : IsWittSubspaceEqPred546 := by
  intro h_step_hyp_18118 hMod h_step_hyp_48474 h_eq_hyp_8100 h_step_hyp_7294 h_step_hyp_52240 h_eq_hyp_2302 core_arithmetic_eq_lem_17460 ι _ _ dep p _ _ W n ζ ξ κ l E P ok h_eq_hyp_4572 s hp h_lin_indep_not_hyp hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := h_step_hyp_52240 dep p W n ζ ξ κ l E P s hMod h_eq_hyp_8100 hp h_lin_indep_not_hyp hcont hunif ok
  obtain ⟨h, χ, h_integral_hyp_32, matrix_linear_mem_lem_1702⟩ := h_step_hyp_7294 dep p W.M κ d.polynomial_rings_eq_lem_2166 P D m h_step_hyp_18118 ok h_eq_hyp_4572
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact h_eq_hyp_2302 dep p W n ζ ξ κ l E d P h_step_hyp_48474 hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := core_arithmetic_eq_lem_17460 dep p D y
    exact ⟨x, χ y, h_integral_hyp_32 y, matrix_linear_mem_lem_1702 x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
