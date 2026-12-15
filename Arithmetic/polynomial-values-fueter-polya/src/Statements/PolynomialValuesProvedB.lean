import Statements.PolynomialValues
import Proofs.CoreArithmetic.AnySectorCoreArithmeticEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs1562

theorem core_arithmetic_eq_lem_10518 : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.Arithmetic2.Deduction.SectorPacking.SectorPacking := rfl
theorem core_arithmetic_eq_lem_2162 : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.Arithmetic2.Deduction.AnySector.sector := rfl
theorem core_arithmetic_eq_lem_560 : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.Arithmetic2.Deduction.AnySector.DegreeTwo := rfl

theorem statement_type_bridge : PolynomialValues.Sectors = (_root_.Arithmetic2.Deduction.AnySector.DegreeTwo ∧ _root_.Arithmetic2.Deduction.SectorPacking.SectorPacking) := rfl

theorem conjecture_proved_entry : PolynomialValues.Sectors := Eq.mpr statement_type_bridge (⟨_root_.Arithmetic2.Deduction.AnySector.core_arithmetic_eq_lem_8232, _root_.Arithmetic2.Deduction.SectorPacking.core_arithmetic_eq_lem_22088⟩ : _root_.Arithmetic2.Deduction.AnySector.DegreeTwo ∧ _root_.Arithmetic2.Deduction.SectorPacking.SectorPacking)

end CoreArithmeticNs1562
