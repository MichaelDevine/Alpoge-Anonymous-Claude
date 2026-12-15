import Statements.EffectiveRidout
import Proofs.CoreArithmetic.RothRidoutExplicit

theorem CoreArithmeticNs3628.definitions_rfl_bridge :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.Arithmetic2.Roth.coefficientNorm ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.Arithmetic2.Roth.logSum ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.Arithmetic2.Roth.RidoutBound ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.Arithmetic2.Roth.RidoutWith ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.Arithmetic2.Roth.ridoutExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs3628.statement_type_bridge :
    EffectiveRidout.Statement = (type_of% @Arithmetic2.Roth.core_arithmetic_eq_lem_2372) :=
  rfl

theorem CoreArithmeticNs3628.conjecture_proved_entry : EffectiveRidout.Statement :=
  @Arithmetic2.Roth.core_arithmetic_eq_lem_2372
