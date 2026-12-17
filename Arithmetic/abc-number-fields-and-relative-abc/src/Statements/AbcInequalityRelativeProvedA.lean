import Statements.AbcInequalityRelative
import Proofs.General.AuxLemmas1367

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofA

theorem aux_eq_lem_6765 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht := rfl
theorem aux_eq_lem_1524 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.aux_sym_4157.finrankIdealLogDef_6 := rfl
theorem aux_eq_lem_457 : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @_root_.aux_sym_5167.AuxNs108.AuxNs3189 := rfl
theorem aux_eq_lem_8537 : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @_root_.aux_sym_5167.AuxNs1036.AbcRelativeFixedDegreeInternal := rfl

theorem aux_sym_1626 : AbcInequalityRelative.RelativeForm = (_root_.aux_sym_5167.AuxNs1036.AbcRelativeFixedDegreeInternal) := rfl

theorem aux_sym_8590 : AbcInequalityRelative.RelativeForm := Eq.mpr aux_sym_1626 _root_.aux_sym_5167.AuxNs1036.aux_lem_11963

end AbcInequalityRelativeProofA
