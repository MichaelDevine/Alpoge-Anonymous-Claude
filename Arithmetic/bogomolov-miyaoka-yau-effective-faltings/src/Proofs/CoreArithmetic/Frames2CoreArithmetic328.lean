import Proofs.CoreArithmetic.Frames2CoreArithmetic110
import Proofs.WittSubspace.Frames2WittSubspaceNs242

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_328 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (h_step_hyp_53868 : WittSubspaceNs242) (one : WittSubspacePointsNs2) : IsMatrixZmodDvdPred :=
  fun lim => one lim h_step_hyp_7424 sub gram h_step_hyp_41156 witt_teichmuller_prop_lem_4 h_step_hyp_53868

theorem core_arithmetic_prop_lem_1962 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (normal : ConvexMeasureNs1516) (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (h_step_hyp_53868 : WittSubspaceNs242) (one : WittSubspacePointsNs2) (unit : WittSubspaceNs530)
    (h_step_hyp_38226 : WittSubspaceRuleNs4) (wittSubspaceDef_454 : MatrixLinearNs1256) : IsWittSubspaceEqPred832 :=
  core_arithmetic_prop_lem_858 h_step_hyp_7424 gram sub normal h_step_hyp_41156 witt_teichmuller_prop_lem_4
    (core_arithmetic_prop_lem_328 h_step_hyp_7424 gram sub h_step_hyp_41156 witt_teichmuller_prop_lem_4 h_step_hyp_53868 one) unit h_step_hyp_38226 wittSubspaceDef_454

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
