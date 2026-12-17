import Statements.SzpiroConjectureSharp
import Proofs.General.AuxLemmas414

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem AuxNs5593.aux_eq_lem_11606 :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.AuxNs3019.DivAtInternal ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.AuxNs3019.AuxNs5239 ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.AuxNs3019.IsModelAtInternal ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.AuxNs3019.aux_sym_708 ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.AuxNs3019.aux_sym_164 ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.AuxNs3019.logMinDisc_2 ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.AuxNs3019.logTameCond_2 ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.AuxNs3019.aux_sym_4971 ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.AuxNs3019.naiveCurveHeightInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs5593.sharpFieldPredicate_eq : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.AuxNs3019.SzpiroFieldSharpWithInternal := rfl

theorem AuxNs5593.jInvariantHeightFieldSharpWith_eq : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.AuxNs3019.JInvariantHeightFieldSharpWithInternal := rfl

theorem AuxNs5593.generalisedSzpiroFieldSharpWith_eq : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.AuxNs3019.GeneralisedSzpiroFieldSharpWithInternal := rfl

theorem AuxNs5593.aux_sym_1626 : SzpiroConjectureSharp.OverField = (type_of% @aux_sym_5167.SharpSzpiroField.aux_sym_4823) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [AuxNs5593.sharpFieldPredicate_eq, AuxNs5593.jInvariantHeightFieldSharpWith_eq, AuxNs5593.generalisedSzpiroFieldSharpWith_eq]; done)
    | (rw [AuxNs5593.sharpFieldPredicate_eq, AuxNs5593.jInvariantHeightFieldSharpWith_eq, AuxNs5593.generalisedSzpiroFieldSharpWith_eq]; rfl)

theorem AuxNs5593.aux_sym_8590 : SzpiroConjectureSharp.OverField :=
  AuxNs5593.aux_sym_1626.mpr @aux_sym_5167.SharpSzpiroField.aux_sym_4823
