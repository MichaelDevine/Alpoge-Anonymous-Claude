import Statements.FourTermEquation
import Proofs.General.AuxLemmas1350

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FourTermEquationProofA

theorem aux_eq_lem_6765 : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @_root_.aux_sym_5167.aux_sym_6426.Field.aux_decl_297 := rfl
theorem aux_eq_lem_1524 : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @_root_.aux_sym_5167.AuxNs2095.auxDef_7252 := rfl
theorem aux_eq_lem_457 : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @_root_.aux_sym_5167.AuxNs2095.OffLinesInternal := rfl

theorem aux_sym_1626 : FourTermEquation.Bound = (_root_.aux_sym_5167.AuxNs2095.OffLinesInternal) := rfl

theorem aux_sym_8590 : FourTermEquation.Bound := Eq.mpr aux_sym_1626 _root_.aux_sym_5167.AuxNs2095.planeOctic_offLines

end FourTermEquationProofA
