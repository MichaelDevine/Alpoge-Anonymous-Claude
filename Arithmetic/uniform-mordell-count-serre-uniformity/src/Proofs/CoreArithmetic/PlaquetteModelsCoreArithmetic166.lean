module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2606CoreArithmetic2186
import Proofs.CoreArithmetic.CoreArithmeticNs2606CoreArithmetic1436

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
variable [Val] {D i x x' w s : ℕ} {p : TensorLiouvilleNs32}
theorem core_arithmetic_prop_lem_166 (h : CoreArithmeticNs2110 D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    IsCoreArithmeticExistsPred20 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (CoreArithmeticNs2606.core_arithmetic_eq_lem_15290 h).elim fun S => CoreArithmeticNs2606.core_arithmetic_eq_lem_23828 S hx hs
theorem core_arithmetic_eq_lem_6366 (h : CoreArithmeticNs2110 D i p x w s) (hs : w ≤ s) : IsCoreArithmeticExistsPred264 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (CoreArithmeticNs2606.core_arithmetic_eq_lem_15290 h).elim fun S => CoreArithmeticNs2606.core_arithmetic_eq_lem_24824 S hs

end PlacedTensorLiouville.PlaquetteModels
