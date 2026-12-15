import Proofs.CoreArithmetic.FlatCoreArithmetic156
import Proofs.CoreArithmetic.CoreArithmeticNs6CoreArithmeticLePart2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic1242Part2
import Proofs.CoreArithmetic.Bounded2MatrixLinearEqPart2
import Proofs.CoreArithmetic.AllDegreesFormFinrankLt68
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe

namespace Arithmetic2.Flat
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_9584 (ring : AbelianHeightsStruct108) (sumDef_50 : IdealStruct28) (frame : FinrankStruct110) : IsCoreArithmeticLePred244 :=
  core_arithmetic_prop_lem_156 ring sumDef_50 frame
    (abs_eq_lem_96 abs_eq_lem_1074 matrix_linear_lt_lem_184 matrix_linear_eq_lem_8628 core_arithmetic_eq_lem_4652) core_arithmetic_eq_lem_16804
    Bounded2.matrix_linear_eq_lem_7804 Bounded2.core_arithmetic_prop_lem_2590

theorem core_arithmetic_prop_lem_2552 (abelian_heights_prop_lem_146 : IsCoreArithmeticLePred244) (h : CoreArithmeticStruct50) (s : CoreArithmeticNs6.WittSubspaceNs1034) :
    SlopeTwoWith CoreArithmeticNs6.IsCoreArithmeticLePred94 (AllDegreesForm.CoreArithmeticNs6.polynomialRingsDef_530 2) ∧ SlopeTwoExplicit :=
  have named := CoreArithmeticNs6.core_arithmetic_eq_lem_23632 h s matrix_linear_eq_lem_11342 core_arithmetic_eq_lem_23668 witt_subspace_ne_zero_lem_8 (B := coreArithmeticDef_1014 2) (by decide)
    fun a ha => abelian_heights_prop_lem_146 2 a two_pos ha
  ⟨named, CoreArithmeticNs6.finrank_log_le_lem_8 named⟩

end Arithmetic2.Flat
