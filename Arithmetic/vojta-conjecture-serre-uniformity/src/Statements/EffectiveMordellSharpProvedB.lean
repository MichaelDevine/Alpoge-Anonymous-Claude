import Statements.EffectiveMordellSharp
import Proofs.CoreArithmetic.AllDegreesAbs314

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs2688

theorem core_arithmetic_eq_lem_10518 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem core_arithmetic_eq_lem_2162 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.Arithmetic2.PlaneModel.Place := rfl
theorem core_arithmetic_eq_lem_560 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic2.PlaneModel.Genus := rfl
theorem core_arithmetic_eq_lem_13312 : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic2.PlaneModel.HasLargeHeight := rfl
theorem core_arithmetic_eq_lem_11688 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.Arithmetic2.IntegralPoints.Type' := rfl
theorem core_arithmetic_eq_lem_23426 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.Arithmetic2.IntegralPoints.AllDegrees.fieldTerm := rfl
theorem core_arithmetic_eq_lem_7358 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.Arithmetic2.IntegralPoints.AllDegrees.Mordell := rfl
theorem core_arithmetic_eq_lem_4298 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.Arithmetic2.IntegralPoints.AllDegrees.Siegel := rfl

theorem statement_type_bridge : EffectiveMordellSharp.AllDegrees = (_root_.Arithmetic2.IntegralPoints.AllDegrees.Mordell ∧ _root_.Arithmetic2.IntegralPoints.AllDegrees.Siegel) := rfl

theorem conjecture_proved_entry : EffectiveMordellSharp.AllDegrees := Eq.mpr statement_type_bridge (⟨_root_.Arithmetic2.IntegralPoints.AllDegrees.core_arithmetic_eq_lem_14214, _root_.Arithmetic2.IntegralPoints.AllDegrees.absDef_314⟩ : _root_.Arithmetic2.IntegralPoints.AllDegrees.Mordell ∧ _root_.Arithmetic2.IntegralPoints.AllDegrees.Siegel)

end CoreArithmeticNs2688
