import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart15
import Proofs.ArtinGalois.AllDegreesFormIdealPrimeMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs134Exp50Part2
import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart12
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic3294Part2
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart34
import Proofs.MatrixLinear.AllDegreesFormIdealExistsPrimePart2
import Proofs.CoreArithmetic.Bounded2MatrixLinearEqPart3
import Proofs.PolynomialRings.CoreArithmeticNs6MvpolyPolyEqPart2
import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2

namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_10332 : IsWittSubspaceLePred44 :=
  fun _ _ hn hb => CoreArithmeticNs6.polynomial_rings_eq_lem_7316 (fun F _ _ T s m J hyp one matrix_eq_zero_lem_168 =>
  CoreArithmeticNs2854.Bounded2.core_arithmetic_prop_lem_122 (core_arithmetic_eq_lem_12924 (G.core_arithmetic_eq_lem_4178.elim convex_measure_eq_lem_6288))
      CoreArithmeticNs2854.Bounded2.core_arithmetic_eq_lem_14064
    CoreArithmeticNs134.core_arithmetic_eq_lem_21848
    (core_arithmetic_eq_lem_7698 core_arithmetic_eq_lem_9768 linear_recurrence_eq_lem_710) matrix_linear_eq_lem_10748 core_arithmetic_eq_lem_16804
        (core_arithmetic_eq_lem_21682 WittSubspaceNs702.core_arithmetic_eq_lem_13332)
    CoreArithmeticNs2854.Bounded2.matrix_linear_eq_lem_7804 CoreArithmeticNs2854.Bounded2.core_arithmetic_prop_lem_2590 F T s m J hyp one
        (by rwa [CoreArithmeticNs2854.Bounded2.finrankLogDef_10, add_comm])) hn hb

end Arithmetic2.RelativeForm
