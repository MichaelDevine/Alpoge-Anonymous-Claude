import Statements.SkolemProblem
import Proofs.CoreArithmetic.Subspace2Computable46
import Proofs.CoreArithmetic.Subspace2LinearRecurrenceEqPart2
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart5
import Proofs.CoreArithmetic.Subspace2CoreArithmetic1046
import Proofs.CoreArithmetic.Subspace2SignsExplicit

set_option smartUnfolding false in
theorem LinearRecurrenceNs32.definitions_rfl_bridge :
    @SkolemProblem.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.Arithmetic2.Roth.Subspace2.recStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.Arithmetic2.Roth.Subspace2.recSeq ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.Arithmetic2.Roth.Subspace2.SkolemBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.Arithmetic2.Roth.Subspace2.recSeqList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.Arithmetic2.Roth.Subspace2.SkolemDecidable ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.Arithmetic2.Roth.Subspace2.SkolemZeroSet ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.Arithmetic2.Roth.Subspace2.IsLinearRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.Arithmetic2.Roth.Subspace2.recurrenceCharPoly ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.Arithmetic2.Roth.Subspace2.IsSimpleRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.Arithmetic2.Roth.Subspace2.torsionBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.Arithmetic2.Roth.Subspace2.ZerosPeriodicFrom ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.Arithmetic2.Roth.Subspace2.skolemPeriod ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.Arithmetic2.Roth.Subspace2.SkolemZerosPeriodic ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.Arithmetic2.Roth.Subspace2.skolemExplicit ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.Arithmetic2.Roth.Subspace2.PositivityThresholdWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.Arithmetic2.Roth.Subspace2.PositivityFiniteWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.Arithmetic2.Roth.Subspace2.recurrenceStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.Arithmetic2.Roth.Subspace2.listRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.Arithmetic2.Roth.Subspace2.IsSimpleList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.Arithmetic2.Roth.Subspace2.signsExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LinearRecurrenceNs32.statement_type_bridge :
    SkolemProblem.Statement = ((type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_16648) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_2814) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_11532) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.computable_eq_lem_334) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_iff_of_computable_lem_4) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_18196) ∧
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_25694)) :=
  rfl

theorem LinearRecurrenceNs32.conjecture_proved_entry : SkolemProblem.Statement :=
  ⟨@Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_16648,
    @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_2814,
    @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_11532,
    @Arithmetic2.Roth.Subspace2.computable_eq_lem_334,
    @Arithmetic2.Roth.Subspace2.core_arithmetic_iff_of_computable_lem_4,
    @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_18196,
    @Arithmetic2.Roth.Subspace2.core_arithmetic_eq_lem_25694⟩
