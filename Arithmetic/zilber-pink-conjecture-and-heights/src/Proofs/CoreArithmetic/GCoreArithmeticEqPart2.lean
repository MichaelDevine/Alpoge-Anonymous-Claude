import Proofs.CoreArithmetic.GCoreArithmeticExists
import Proofs.CoreArithmetic.GCoreArithmeticEqPart8
import Proofs.CoreArithmetic.PlaquetteModelsFourPlaquetteInapproximablePart2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart21

namespace Arithmetic2.G
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_4178 : IsConvexMeasureExistsPred10 :=
  let ⟨c⟩ := PlaquetteModels.four_plaquette_inapproximable.core_arithmetic_eq_lem_14512
  LiouvilleMeasureExtraction.convexMeasureDef_26 c

theorem core_arithmetic_prop_lem_996 (hD : PrimeStruct62 MatrixLinearNs1650.coreArithmeticDef_364) (hW : IsCoreArithmeticLtPred18 MatrixLinearNs1650.coreArithmeticDef_364)
    (hA : IsCoreArithmeticEqPred340 MatrixLinearNs1650.coreArithmeticDef_364) (hR : CoreArithmeticNs1428 MatrixLinearNs1650.coreArithmeticDef_364) (hB : IsCoreArithmeticEqPred2820 MatrixLinearNs1650.coreArithmeticDef_364) : IsWittSubspaceExistsPred10 :=
  core_arithmetic_prop_lem_2928 (fun R _ => core_arithmetic_eq_lem_10034 core_arithmetic_eq_lem_4178 R) hD hW hA hR hB

end Arithmetic2.G
