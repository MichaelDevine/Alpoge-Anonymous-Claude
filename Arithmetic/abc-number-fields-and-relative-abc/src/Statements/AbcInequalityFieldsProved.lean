import Statements.AbcInequalityFields
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart32
import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2590Part2
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticEqPart6
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticEqPart8

set_option smartUnfolding false in
theorem CoreArithmeticNs2140.definitions_rfl_bridge :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.AbcStatement.SharpInequalityAt ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.AbcStatement.SharpInequalityAllDegrees ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.Arithmetic2.FixedDegree.SharpInequalityFixedDegree ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.Arithmetic2.AllDegreesForm.Bounded2.InequalityFixedDegree :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs2140.statement_type_bridge :
    AbcInequalityFields.Statement = ((type_of% (Arithmetic2.RelativeForm.core_arithmetic_eq_lem_4996 Arithmetic2.RelativeForm.core_arithmetic_eq_lem_7888)) ∧
      (type_of% Arithmetic2.FixedDegree.core_arithmetic_eq_lem_17860) ∧
      (type_of% Arithmetic2.AllDegreesForm.Bounded2.core_arithmetic_eq_lem_19242)) :=
  rfl

theorem CoreArithmeticNs2140.conjecture_proved_entry : AbcInequalityFields.Statement :=
  ⟨(Arithmetic2.RelativeForm.core_arithmetic_eq_lem_4996 Arithmetic2.RelativeForm.core_arithmetic_eq_lem_7888),
    Arithmetic2.FixedDegree.core_arithmetic_eq_lem_17860,
    Arithmetic2.AllDegreesForm.Bounded2.core_arithmetic_eq_lem_19242⟩
