import Statements.SkolemPositivity
import Proofs.Polynomial.PolyComplexEventuallyEqZero
import Proofs.Computability.ComputableList7

theorem SkolemPositivityProof.aux_eq_lem_11606 :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs380.SatisfiesIntegerRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.aux_sym_5167.AuxNs191.AuxNs380.recurrenceCharPoly_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.aux_sym_5167.AuxNs191.AuxNs380.auxDef_661 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.aux_sym_5167.AuxNs191.AuxNs380.expPolySum_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.aux_sym_5167.AuxNs191.AuxNs380.skolemPeriod_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9667 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9754 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.aux_sym_5167.AuxNs191.AuxNs380.IsSimpleListInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsRecurrenceInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsClassFormInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsRecListInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.aux_sym_5167.AuxNs191.AuxNs80.aux_sym_10675 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.aux_sym_5167.AuxNs191.AuxNs80.dominantIndices_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.aux_sym_5167.AuxNs191.AuxNs80.dominantPartInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.aux_sym_5167.AuxNs191.AuxNs80.dominantDegree_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.aux_sym_5167.AuxNs191.AuxNs80.dominantLeadInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.aux_sym_5167.AuxNs191.AuxNs80.dominantCount_2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsStableClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsOscillatingClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsCriticalClassInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.aux_sym_5167.AuxNs191.AuxNs80.IsTameClassInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.aux_sym_5167.AuxNs191.AuxNs80.ClassesSatisfyInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.aux_sym_5167.AuxNs191.AuxNs80.ClassFormExistsInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.aux_sym_5167.AuxNs191.AuxNs80.ClassFormCountInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.aux_sym_5167.AuxNs191.AuxNs80.SignThresholdWithInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.aux_sym_5167.AuxNs191.AuxNs80.SignThresholdEffectiveInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.aux_sym_5167.AuxNs191.AuxNs80.ClassDichotomyWithInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.aux_sym_5167.AuxNs191.AuxNs80.ClassDichotomyEffectiveInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.aux_sym_5167.AuxNs191.AuxNs80.PositivityDecisionOnInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.aux_sym_5167.AuxNs191.AuxNs80.UltimatePositivityDecisionOnInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.aux_sym_5167.AuxNs191.AuxNs80.PositivityStableOrOscillatingInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.aux_sym_5167.AuxNs191.AuxNs80.PositivitySimpleDominantInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.aux_sym_5167.AuxNs191.AuxNs80.PositivityTameInternal ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.aux_sym_5167.AuxNs191.AuxNs80.PositivityOrderFiveInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemPositivityProof.aux_sym_1626 :
    SkolemPositivity.Statement = ((type_of% @aux_sym_5167.AuxNs191.AuxNs80.classFormExists) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.classFormCount) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.signThresholdEffective) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.positivityStableOrOscillating) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.positivityTame) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.positivitySimpleDominant) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.positivityOrderFive) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.list_eq_zero_lem_3) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.positivitySimpleInternal) ∧
      (type_of% @aux_sym_5167.AuxNs191.AuxNs80.ultimatePositivitySimpleInternal)) :=
  rfl

theorem SkolemPositivityProof.aux_sym_8590 : SkolemPositivity.Statement :=
  ⟨@aux_sym_5167.AuxNs191.AuxNs80.classFormExists,
    @aux_sym_5167.AuxNs191.AuxNs80.classFormCount,
    @aux_sym_5167.AuxNs191.AuxNs80.signThresholdEffective,
    @aux_sym_5167.AuxNs191.AuxNs80.positivityStableOrOscillating,
    @aux_sym_5167.AuxNs191.AuxNs80.positivityTame,
    @aux_sym_5167.AuxNs191.AuxNs80.positivitySimpleDominant,
    @aux_sym_5167.AuxNs191.AuxNs80.positivityOrderFive,
    @aux_sym_5167.AuxNs191.AuxNs80.list_eq_zero_lem_3,
    @aux_sym_5167.AuxNs191.AuxNs80.positivitySimpleInternal,
    @aux_sym_5167.AuxNs191.AuxNs80.ultimatePositivitySimpleInternal⟩

theorem SkolemPositivityProof.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @aux_sym_5167.AuxNs191.AuxNs380.positivityDecisionInternal) :=
  rfl

theorem SkolemPositivityProof.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @aux_sym_5167.AuxNs191.AuxNs380.positivityDecisionInternal :=
  SkolemPositivityProof.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
