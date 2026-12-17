import Statements.EffectiveRidout
import Proofs.Polynomial.PolyLogFinset

theorem AuxNs6224.aux_eq_lem_11606 :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.aux_sym_5167.AuxNs191.AuxNs382 ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.aux_sym_5167.AuxNs191.aux_decl_1018 ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.aux_sym_5167.AuxNs191.RidoutBoundInternal ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.aux_sym_5167.AuxNs191.RidoutWithInternal ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.aux_sym_5167.AuxNs191.ridoutExplicitInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs6224.aux_sym_1626 :
    EffectiveRidout.Statement = (type_of% @aux_sym_5167.AuxNs191.effectiveRidout) :=
  rfl

theorem AuxNs6224.aux_sym_8590 : EffectiveRidout.Statement :=
  @aux_sym_5167.AuxNs191.effectiveRidout
