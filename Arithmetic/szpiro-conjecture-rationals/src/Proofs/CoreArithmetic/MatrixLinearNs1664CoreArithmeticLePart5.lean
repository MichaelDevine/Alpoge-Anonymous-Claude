import Proofs.CoreArithmetic.MatrixLinearNs1664CardLe608
import Proofs.PolynomialRings.MatrixLinearNs1664CardLe770
import Proofs.PolynomialRings.MatrixLinearNs1664PrimeZmodLe
import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmeticLePart6
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLog
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part2
import Proofs.CoreArithmetic.WittSubspaceNs392CoreArithmeticEq
import Proofs.CoreArithmetic.ConvexMeasureNs16CoreArithmeticEq
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEqPart4

namespace Arithmetic2.MatrixLinearNs1664

theorem core_arithmetic_le_lem_4150 : IsCoreArithmeticPropPred82 PolynomialRingsNs32 coreArithmeticDef_2280 :=
  polynomial_rings_eq_lem_1614 _ (core_arithmetic_eq_lem_6700 PolynomialRingsNs1992.core_arithmetic_eq_lem_14550 _ (witt_subspace_le_lem_1042 (CoreArithmeticNs128.coreArithmeticDef_2498 Variants.ConvexMeasureNs16.core_arithmetic_eq_lem_18480)))

theorem core_arithmetic_prop_lem_3978 (sum_mem_of_ideal_lem_10 : ∀ j, 2 ≤ j → IsLogCoprimeLePred2 j (abelianHeightsDef_622 coreArithmeticDef_2280 j)) (size : IsCoreArithmeticLePred398) (nat : IsCoreArithmeticLePred302)
    (h : IsCoreArithmeticExistsPred498) : AbcStatement.IsCoreArithmeticEqPred820 ∧ AbcStatement.IsLogCoprimeLePred6 :=
  ⟨core_arithmetic_prop_lem_376 sum_mem_of_ideal_lem_10 (core_arithmetic_le_lem_2924 size) nat, fun a b c ha hb hab e hc hl => by
    simpa using core_arithmetic_prop_lem_2002 sum_mem_of_ideal_lem_10 (core_arithmetic_le_lem_2924 size) h a b c ha hb hab e hc (by simpa using hl)⟩

end Arithmetic2.MatrixLinearNs1664
