import Statements.EffectiveMordellDefinitions
import Proofs.CoreArithmetic.CurveHeightsCombinatoricsGraphNs350
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs3082

theorem core_arithmetic_eq_lem_23962 : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.Arithmetic2.SmoothCurve.PlaneGenus :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (ArtinGaloisNs2652.model G))

theorem statement_type_bridge : EffectiveMordell.Statement ↔
    ((type_of% @_root_.Arithmetic2.CurveHeights.CombinatoricsGraphNs350) ∧ (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_23962)) :=
  and_congr (Iff.of_eq ArtinGaloisNs2652.definitions_rfl_bridge.2.2.2.2.2.1) core_arithmetic_eq_lem_23962

theorem conjecture_proved_entry : EffectiveMordell.Statement :=
  statement_type_bridge.mpr ⟨_root_.Arithmetic2.CurveHeights.CombinatoricsGraphNs350, _root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_23962⟩

theorem row : EffectiveMordell.JointStatement := ArtinGaloisNs2652.row conjecture_proved_entry

end CoreArithmeticNs3082

end
