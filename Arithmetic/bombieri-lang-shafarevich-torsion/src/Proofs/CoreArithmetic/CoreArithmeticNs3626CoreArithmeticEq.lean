import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

theorem core_arithmetic_eq_lem_2140 : PrimeZmodStruct6 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s h_le_hyp_6800 h_eq_hyp_8564 hp2 h_lin_indep_not_hyp hcont hunif h_step_hyp_7150
  obtain ⟨d, c, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_eq_hyp_8564 p W n ζ ξ κ l dep E s hp2 h_lin_indep_not_hyp hcont hunif
  obtain ⟨D, ⟨u, hu⟩, absDef_164⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and (h_le_hyp_6800 p (ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) W.M κ d.polynomial_rings_eq_lem_2166 P h_step_hyp_7150 c)).exists
  obtain ⟨m, hm⟩ := absDef_164 u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (InjSurjStruct dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (InjSurjStruct dep T) b
