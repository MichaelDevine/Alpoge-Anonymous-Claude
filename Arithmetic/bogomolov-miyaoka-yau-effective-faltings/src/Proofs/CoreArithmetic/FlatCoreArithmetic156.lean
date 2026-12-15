import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart15
import Proofs.CoreArithmetic.GCoreArithmeticEqPart2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart18
import Proofs.LinearRecurrence.AllDegreesFormLinearRecurrenceEq
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart2
import Proofs.CoreArithmetic.AllDegreesFormMatrixPrime4
import Proofs.CoreArithmetic.CoreArithmeticNs134Exp50
import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart4
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic3294
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.Bounded2CoreArithmetic1478Part2
import Proofs.CoreArithmetic.FlatCoreArithmetic1014

namespace Arithmetic2.Flat
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_prop_lem_156 (ring : AbelianHeightsStruct108) (sumDef_50 : IdealStruct28) (frame : FinrankStruct110) (basis : WittSubspaceNs172)
    (h_step_hyp_61494 : CoreArithmeticStruct464) (matrix_linear_eq_lem_7804 : Bounded2.ArtinGaloisNs206) (core_arithmetic_prop_lem_2590 : Bounded2.WittSubspaceNs1034) : IsCoreArithmeticLePred244 :=
  core_arithmetic_eq_lem_16540 ring fun F _ _ T s m J hyp one matrix_eq_zero_lem_168 =>
    Bounded2.core_arithmetic_prop_lem_122 (core_arithmetic_eq_lem_12924 (G.core_arithmetic_eq_lem_4178.elim convex_measure_eq_lem_6288)) Bounded2.core_arithmetic_eq_lem_14064 CoreArithmeticNs134.core_arithmetic_eq_lem_21848
      (core_arithmetic_eq_lem_7698 core_arithmetic_eq_lem_9768 linear_recurrence_eq_lem_710) ring sumDef_50 frame basis h_step_hyp_61494 (core_arithmetic_eq_lem_21682 WittSubspaceNs702.core_arithmetic_eq_lem_13332)
      matrix_linear_eq_lem_7804 core_arithmetic_prop_lem_2590 F T s m J hyp one (CoreArithmeticNs6.finrank_log_iff_lem.1 matrix_eq_zero_lem_168)

end Arithmetic2.Flat
