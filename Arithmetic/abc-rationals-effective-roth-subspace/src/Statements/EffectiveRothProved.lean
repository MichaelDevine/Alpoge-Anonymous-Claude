import Statements.EffectiveRoth
import Proofs.PolynomialRings.RothTheoremRothExplicitThreshold

theorem CoreArithmeticNs1472.definitions_rfl_bridge :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @_root_.ExplicitBounds.RothTheorem.rothExplicitThreshold :=
  rfl

theorem CoreArithmeticNs1472.statement_type_bridge :
    EffectiveRoth.Statement = (type_of% @ExplicitBounds.RothTheorem.abs_lt_of_poly_log_lem) :=
  rfl

theorem CoreArithmeticNs1472.conjecture_proved_entry : EffectiveRoth.Statement :=
  @ExplicitBounds.RothTheorem.abs_lt_of_poly_log_lem
