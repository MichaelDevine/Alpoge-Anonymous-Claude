import Statements.UniformMordellCountDefinitions
import Proofs.General.AuxLemmas1265

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountProof

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.aux_sym_5167.CurveBoundsInternal.auxDef_8252 := rfl

theorem aux_sym_1626 : UniformMordellCount.Statement ↔ (type_of% @_root_.aux_sym_5167.AuxNs2369.uniformMordellCount) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact AuxNs2345.points _

theorem aux_sym_8590 : UniformMordellCount.Statement := aux_sym_1626.mpr _root_.aux_sym_5167.AuxNs2369.uniformMordellCount

end UniformMordellCountProof

end
