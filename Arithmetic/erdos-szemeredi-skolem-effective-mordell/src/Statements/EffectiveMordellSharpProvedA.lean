import Statements.EffectiveMordellSharp
import Proofs.CoreArithmetic.CurveHeightsCombinatoricsGraphNs350

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs1328

theorem core_arithmetic_eq_lem_10518 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem core_arithmetic_eq_lem_2162 : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.Arithmetic2.D.Smooth2 := rfl
theorem core_arithmetic_eq_lem_560 : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.Arithmetic2.D.SuperellipticCondition := rfl
theorem core_arithmetic_eq_lem_13312 : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.Arithmetic2.D.hP_2 := rfl
theorem core_arithmetic_eq_lem_11688 : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.Arithmetic2.D.hU_2 := rfl
theorem core_arithmetic_eq_lem_23426 : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.Arithmetic2.CurveHeights.Superelliptic := rfl
theorem core_arithmetic_eq_lem_7358 : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.Arithmetic2.CurveHeights.SmoothPlane := rfl

theorem statement_type_bridge : EffectiveMordellSharp.Special = (_root_.Arithmetic2.CurveHeights.SmoothPlane ∧ _root_.Arithmetic2.CurveHeights.Superelliptic) := rfl

theorem conjecture_proved_entry : EffectiveMordellSharp.Special := Eq.mpr statement_type_bridge (⟨_root_.Arithmetic2.CurveHeights.abelian_heights_eq_lem_720, _root_.Arithmetic2.CurveHeights.abelian_heights_eq_lem_2002⟩ : _root_.Arithmetic2.CurveHeights.SmoothPlane ∧ _root_.Arithmetic2.CurveHeights.Superelliptic)

end CoreArithmeticNs1328
