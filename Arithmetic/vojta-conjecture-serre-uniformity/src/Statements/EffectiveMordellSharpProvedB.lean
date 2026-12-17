import Statements.EffectiveMordellSharp
import Proofs.General.AuxLemmas1234

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofB

theorem aux_eq_lem_6765 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht := rfl
theorem aux_eq_lem_1524 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.aux_sym_5167.AuxNs5932.aux_sym_9762 := rfl
theorem aux_eq_lem_457 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.aux_sym_5167.AuxNs5932.AuxNs3968 := rfl
theorem aux_eq_lem_8537 : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.aux_sym_5167.AuxNs5932.auxDef_9401 := rfl
theorem aux_eq_lem_7511 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.aux_sym_5167.AuxNs4750.auxDef_11957 := rfl
theorem aux_eq_lem_15150 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.aux_sym_5167.AuxNs4750.AuxNs3829.fieldTermInternal := rfl
theorem aux_eq_lem_4791 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.aux_sym_5167.AuxNs4750.AuxNs3829.numberFieldDef_31 := rfl
theorem siegel_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs1421 := rfl

theorem aux_sym_1626 : EffectiveMordellSharp.AllDegrees = (_root_.aux_sym_5167.AuxNs4750.AuxNs3829.numberFieldDef_31 ∧ _root_.aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs1421) := rfl

theorem aux_sym_8590 : EffectiveMordellSharp.AllDegrees := Eq.mpr aux_sym_1626 (⟨_root_.aux_sym_5167.AuxNs4750.AuxNs3829.mordell_allDegrees, _root_.aux_sym_5167.AuxNs4750.AuxNs3829.aux_sym_5808⟩ : _root_.aux_sym_5167.AuxNs4750.AuxNs3829.numberFieldDef_31 ∧ _root_.aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs1421)

end EffectiveMordellSharpProofB
