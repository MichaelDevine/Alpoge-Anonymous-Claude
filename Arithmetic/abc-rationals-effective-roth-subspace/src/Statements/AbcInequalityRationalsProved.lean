import Statements.AbcInequalityRationals
import Proofs.CoreArithmetic.Arithmetic2PrimePart2

set_option smartUnfolding false in
theorem CoreArithmeticNs530.definitions_rfl_bridge :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.AbcStatement.naturalRadical ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.AbcStatement.NaturalInequalityAt ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.AbcStatement.AbcInequality :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs530.statement_type_bridge :
    AbcInequalityRationals.Statement = (type_of% Arithmetic2.core_arithmetic_eq_lem_10600) :=
  rfl

theorem CoreArithmeticNs530.conjecture_proved_entry : AbcInequalityRationals.Statement :=
  Arithmetic2.core_arithmetic_eq_lem_10600
