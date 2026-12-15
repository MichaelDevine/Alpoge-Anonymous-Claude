import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart8
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart4
import Proofs.CoreArithmetic.SmoothCurveCoreArithmetic2756
import Proofs.CoreArithmetic.SmoothCurveHeightAckermannBounds

namespace Arithmetic2.SmoothCurve

theorem core_arithmetic_eq_lem_7278 : DiscMordell fun s => ack 19 (s + 5) :=
  core_arithmetic_prop_lem_2756 (G' := fun s => ack 19 (s + 5)) core_arithmetic_eq_lem_8620 core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_11450 (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((core_arithmetic_eq_lem_17632 s).1 n le F E P u f α S deg a b c).trans
      (polynomial_rings_le_lem_68 S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((core_arithmetic_eq_lem_17632 s).2 g pos).2 n le).1

theorem core_arithmetic_eq_lem_16794 : SharpMordellWith fun s => ack 19 (s + 5) := core_arithmetic_eq_lem_24906 core_arithmetic_eq_lem_11656 core_arithmetic_eq_lem_7278

end Arithmetic2.SmoothCurve
