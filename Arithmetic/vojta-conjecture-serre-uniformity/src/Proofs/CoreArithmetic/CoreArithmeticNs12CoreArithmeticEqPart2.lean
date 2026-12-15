import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

theorem core_arithmetic_eq_lem_2650 : IsPrimeEqPred120 := by
  intro p _ _ W h
  refine ⟨fun x y => ConvexMeasureNs210.convex_measure_eq_lem_4974 _ h x y, fun n x hu hd hx => ?_⟩
  have abs_le_lem_984 := ConvexMeasureNs826.convex_measure_prop_lem_716 _ (W.prop_fld_1460 h Unit) n.matrix_linear_eq_lem_3368 hx
  change FilteredRingGrading.WittSubspacePointsNs4 (h • n.up) (h • n.deriv_norm_integral_le_lem_2) (h • x) at abs_le_lem_984
  rwa [hu, hd] at abs_le_lem_984

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
