import Statements.AbcInequalityRelative
import Proofs.General.AuxLemmas733

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofB

theorem aux_eq_lem_6765 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht := rfl
theorem aux_eq_lem_1524 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.aux_sym_4157.finrankIdealLogDef_6 := rfl
theorem aux_eq_lem_457 : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.aux_sym_5167.Flat.AllFieldsAtInternal := rfl
theorem aux_eq_lem_8537 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.aux_sym_5167.Flat.SlopeTwoWithInternal := rfl
theorem aux_eq_lem_7511 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.aux_sym_5167.Flat.SlopeOneWithInternal := rfl
theorem aux_eq_lem_15150 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.aux_sym_5167.Flat.SlopeTwoExplicitInternal := rfl
theorem aux_eq_lem_4791 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.aux_sym_5167.Flat.SlopeOneExplicit2 := rfl

theorem aux_sym_1626 : AbcInequalityRelative.AllDegrees = (_root_.aux_sym_5167.Flat.SlopeTwoExplicitInternal ∧ _root_.aux_sym_5167.Flat.SlopeOneExplicit2) := rfl

theorem aux_sym_8590 : AbcInequalityRelative.AllDegrees := Eq.mpr aux_sym_1626 (⟨_root_.aux_sym_5167.Flat.slopeTwoExplicit, _root_.aux_sym_5167.Flat.slopeOneExplicit⟩ : _root_.aux_sym_5167.Flat.SlopeTwoExplicitInternal ∧ _root_.aux_sym_5167.Flat.SlopeOneExplicit2)

end AbcInequalityRelativeProofB
