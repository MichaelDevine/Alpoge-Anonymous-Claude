import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs2MatrixLinearExists

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_5168 : IsDetNormNeZeroPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2 → IsDiffSumEventuallyPred := fun _ _ dl _ _ _ _ _ G => ⟨CoreArithmeticNs2.tensorLiouvilleDef_76 G dl, fun _ _ _ _ _ => CoreArithmeticNs2.sumDef, fun _ _ => CoreArithmeticNs2.val_le_lem_110⟩

end ProjectiveVarieties.CoreArithmeticNs3214
