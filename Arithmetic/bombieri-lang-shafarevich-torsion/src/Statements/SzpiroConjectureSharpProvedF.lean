import Statements.SzpiroConjectureSharp
import Proofs.CoreArithmetic.CoreArithmeticNs2772CoreArithmetic1810

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem CoreArithmeticNs3286.definitions_rfl_bridge :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.Corollaries.DivAt ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.Corollaries.IntegralAt ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.Corollaries.IsModelAt ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.Corollaries.minDiscOrd ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.Corollaries.condExp ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.Corollaries.logMinDisc ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.Corollaries.logTameCond ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.Corollaries.jInv ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.Corollaries.naiveCurveHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs3286.core_arithmetic_eq_lem_23382 : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries.SzpiroFieldSharpWith := rfl

theorem CoreArithmeticNs3286.core_arithmetic_eq_lem_25514 : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.Corollaries.JInvariantHeightFieldSharpWith := rfl

theorem CoreArithmeticNs3286.core_arithmetic_eq_lem_6334 : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.Corollaries.GeneralisedSzpiroFieldSharpWith := rfl

theorem CoreArithmeticNs3286.statement_type_bridge : SzpiroConjectureSharp.OverField = (type_of% @Arithmetic2.CoreArithmeticNs2772.core_arithmetic_eq_lem_10868) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [CoreArithmeticNs3286.core_arithmetic_eq_lem_23382, CoreArithmeticNs3286.core_arithmetic_eq_lem_25514, CoreArithmeticNs3286.core_arithmetic_eq_lem_6334]; done)
    | (rw [CoreArithmeticNs3286.core_arithmetic_eq_lem_23382, CoreArithmeticNs3286.core_arithmetic_eq_lem_25514, CoreArithmeticNs3286.core_arithmetic_eq_lem_6334]; rfl)

theorem CoreArithmeticNs3286.conjecture_proved_entry : SzpiroConjectureSharp.OverField :=
  CoreArithmeticNs3286.statement_type_bridge.mpr @Arithmetic2.CoreArithmeticNs2772.core_arithmetic_eq_lem_10868
