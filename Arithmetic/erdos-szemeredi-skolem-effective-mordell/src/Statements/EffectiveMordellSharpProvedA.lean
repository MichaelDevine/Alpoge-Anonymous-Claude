import Statements.EffectiveMordellSharp
import Proofs.NumberField.NumberFieldMod27

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofA

theorem aux_eq_lem_6765 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht := rfl
theorem aux_eq_lem_1524 : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.aux_sym_5167.D.auxDef_101 := rfl
theorem aux_eq_lem_457 : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.aux_sym_5167.D.SuperellipticConditionInternal := rfl
theorem aux_eq_lem_8537 : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.aux_sym_5167.D.mvpolyCoeffSumDef := rfl
theorem aux_eq_lem_7511 : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.aux_sym_5167.D.auxDef_24 := rfl
theorem aux_eq_lem_15150 : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.aux_sym_5167.AuxNs1710.AuxNs3378 := rfl
theorem aux_eq_lem_4791 : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.aux_sym_5167.AuxNs1710.numberFieldMvpolyFinrankDef_114 := rfl

theorem aux_sym_1626 : EffectiveMordellSharp.Special = (_root_.aux_sym_5167.AuxNs1710.numberFieldMvpolyFinrankDef_114 ∧ _root_.aux_sym_5167.AuxNs1710.AuxNs3378) := rfl

theorem aux_sym_8590 : EffectiveMordellSharp.Special := Eq.mpr aux_sym_1626 (⟨_root_.aux_sym_5167.AuxNs1710.aux_lem_7320, _root_.aux_sym_5167.AuxNs1710.aux_lem_20620⟩ : _root_.aux_sym_5167.AuxNs1710.numberFieldMvpolyFinrankDef_114 ∧ _root_.aux_sym_5167.AuxNs1710.AuxNs3378)

end EffectiveMordellSharpProofA
