import Statements.SkolemProblem
import Proofs.Computability.Computable70
import Proofs.Computability.Computable71
import Proofs.General.AuxLemmas985
import Proofs.Computability.ComputableList7
import Proofs.Finset.DetExpFinset

set_option smartUnfolding false in
theorem AuxNs1209.aux_eq_lem_11606 :
    @SkolemProblem.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.aux_sym_5167.AuxNs191.AuxNs380.recStep_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.aux_sym_5167.AuxNs191.AuxNs380.recSeq_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SkolemBoundInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.aux_sym_5167.AuxNs191.AuxNs380.recSeqList_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SkolemDecidableInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SkolemZeroSetInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SatisfiesIntegerRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.aux_sym_5167.AuxNs191.AuxNs380.recurrenceCharPoly_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs380.IsSimpleRecurrenceInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.aux_sym_5167.AuxNs191.AuxNs380.auxDef_661 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.aux_sym_5167.AuxNs191.AuxNs380.ZerosPeriodicFromInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.aux_sym_5167.AuxNs191.AuxNs380.skolemPeriod_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SkolemZerosPeriodicInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.aux_sym_5167.AuxNs191.AuxNs380.skolemExplicitInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.aux_sym_5167.AuxNs191.AuxNs380.PositivityThresholdWithInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.aux_sym_5167.AuxNs191.AuxNs380.PositivityFiniteWithInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9667 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9754 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.aux_sym_5167.AuxNs191.AuxNs380.IsSimpleListInternal ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.aux_sym_5167.AuxNs191.AuxNs380.signsExplicitInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs1209.aux_sym_1626 :
    SkolemProblem.Statement = ((type_of% @aux_sym_5167.AuxNs191.AuxNs380.skolemDecidable) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.skolemZeroSet) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.skolemBound_explicit_internal) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.computable_skolemExplicit_internal) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.positivityDecisionInternal) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.skolemZerosPeriodic_explicit_internal) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.positivity_explicit_internal)) :=
  rfl

theorem AuxNs1209.aux_sym_8590 : SkolemProblem.Statement :=
  ⟨@aux_sym_5167.AuxNs191.AuxNs380.skolemDecidable,
    @aux_sym_5167.AuxNs191.AuxNs380.skolemZeroSet,
    @aux_sym_5167.AuxNs191.AuxNs380.skolemBound_explicit_internal,
    @aux_sym_5167.AuxNs191.AuxNs380.computable_skolemExplicit_internal,
    @aux_sym_5167.AuxNs191.AuxNs380.positivityDecisionInternal,
    @aux_sym_5167.AuxNs191.AuxNs380.skolemZerosPeriodic_explicit_internal,
    @aux_sym_5167.AuxNs191.AuxNs380.positivity_explicit_internal⟩
