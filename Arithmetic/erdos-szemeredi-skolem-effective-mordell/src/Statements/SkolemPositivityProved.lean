import Statements.SkolemPositivity
import Proofs.CoreArithmetic.PositivityNatDegEq
import Proofs.CoreArithmetic.Subspace2CoreArithmetic1046

theorem LinearRecurrenceNs160.definitions_rfl_bridge :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.Arithmetic2.Roth.Subspace2.IsLinearRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.Arithmetic2.Roth.Subspace2.recurrenceCharPoly ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.Arithmetic2.Roth.Subspace2.torsionBound ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.Arithmetic2.Roth.Subspace2.expPolySum ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.Arithmetic2.Roth.Subspace2.skolemPeriod ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.Arithmetic2.Roth.Subspace2.recurrenceStep ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.Arithmetic2.Roth.Subspace2.listRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.Arithmetic2.Roth.Subspace2.IsSimpleList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.Arithmetic2.Roth.Positivity.IsRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.Arithmetic2.Roth.Positivity.IsClassForm ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.Arithmetic2.Roth.Positivity.IsRecList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.Arithmetic2.Roth.Positivity.dominantModulus ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.Arithmetic2.Roth.Positivity.dominantIndices ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.Arithmetic2.Roth.Positivity.dominantPart ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.Arithmetic2.Roth.Positivity.dominantDegree ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.Arithmetic2.Roth.Positivity.dominantLead ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.Arithmetic2.Roth.Positivity.dominantCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.Arithmetic2.Roth.Positivity.IsStableClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.Arithmetic2.Roth.Positivity.IsOscillatingClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.Arithmetic2.Roth.Positivity.IsCriticalClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.Arithmetic2.Roth.Positivity.IsTameClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.Arithmetic2.Roth.Positivity.ClassesSatisfy ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.Arithmetic2.Roth.Positivity.ClassFormExists ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.Arithmetic2.Roth.Positivity.ClassFormCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.Arithmetic2.Roth.Positivity.SignThresholdWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.Arithmetic2.Roth.Positivity.SignThresholdEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.Arithmetic2.Roth.Positivity.ClassDichotomyWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.Arithmetic2.Roth.Positivity.ClassDichotomyEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.Arithmetic2.Roth.Positivity.PositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.Arithmetic2.Roth.Positivity.UltimatePositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.Arithmetic2.Roth.Positivity.PositivityStableOrOscillating ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.Arithmetic2.Roth.Positivity.PositivitySimpleDominant ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.Arithmetic2.Roth.Positivity.PositivityTame ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.Arithmetic2.Roth.Positivity.PositivityOrderFive :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LinearRecurrenceNs160.statement_type_bridge :
    SkolemPositivity.Statement = ((type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_13542) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_15134) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_13146) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_18398) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_24052) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_8020) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_6466) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_eq_zero_lem_978) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_iff_of_computable_lem_2) ∧
      (type_of% @Arithmetic2.Roth.Positivity.core_arithmetic_iff_of_computable_lem)) :=
  rfl

theorem LinearRecurrenceNs160.conjecture_proved_entry : SkolemPositivity.Statement :=
  ⟨@Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_13542,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_15134,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_13146,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_18398,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_24052,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_8020,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_lem_6466,
    @Arithmetic2.Roth.Positivity.core_arithmetic_eq_zero_lem_978,
    @Arithmetic2.Roth.Positivity.core_arithmetic_iff_of_computable_lem_2,
    @Arithmetic2.Roth.Positivity.core_arithmetic_iff_of_computable_lem⟩

theorem LinearRecurrenceNs160.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_iff_of_computable_lem_4) :=
  rfl

theorem LinearRecurrenceNs160.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @Arithmetic2.Roth.Subspace2.core_arithmetic_iff_of_computable_lem_4 :=
  LinearRecurrenceNs160.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
