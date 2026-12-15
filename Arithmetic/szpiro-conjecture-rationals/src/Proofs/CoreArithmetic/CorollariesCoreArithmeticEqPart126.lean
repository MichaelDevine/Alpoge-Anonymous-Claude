module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

def IsCoreArithmeticEqPred2208 : Prop :=
  IsTendstoNeZeroPred → IsAbsExistsPred128 → IsWittSubspaceIffPred10 → IsWittSubspaceExistsPred236 → IsWittSubspaceExistsPred290

theorem core_arithmetic_prop_lem_2448 (hL : IsTendstoNeZeroPred) (h : IsCoreArithmeticEqPred2208) :
    IsWittSubspaceEqPred152 :=
  fun hC IsConvexMeasureExistsPred82 h_step_hyp_1820 ↦ h hL hC IsConvexMeasureExistsPred82 h_step_hyp_1820

end Corollaries
