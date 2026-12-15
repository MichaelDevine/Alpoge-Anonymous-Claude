import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace WittSubspaceNs812

theorem witt_eq_lem_132 {A : ConvexMeasureReductionNs} (π : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16) : IsConvexMeasureExistsPred2 (coeffDef_52 (π.2 s)) = (Pair.tensor_liouville_le_lem_2 π s, 1) := by
  simp [coeffDef_52, IsConvexMeasureExistsPred2, Pair.tensor_liouville_le_lem_2, WittVector.constantCoeff_apply]

end WittSubspaceNs812

open WittSubspaceNs812 in
theorem inj_zmod_eq_lem_8 : WittSubspaceNs812 := by
  intro A k R H N z C π E' s h_step_hyp_26672 hinj hoff
  have inj : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod π.1)) :=
    Heights.CoreArithmeticNs1622.inj_zmod_eq_lem.comp hinj
  unfold primeDef_4
  rw [MatrixLinearNs370.convex_measure_eq_lem_7620 π.1 _ _ _ E' (fun v => zmodZmodDef_250 (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), witt_eq_lem_132, E'.convex_measure_ne_zero_lem_170 hoff]
  · simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_step_hyp_26672.1 v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, zmodZmodDef_250, IsConvexMeasureExistsPred2]
  · rw [inj.extend_apply, h_step_hyp_26672.2.1 v, C.convexMeasureDef_462 v]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
