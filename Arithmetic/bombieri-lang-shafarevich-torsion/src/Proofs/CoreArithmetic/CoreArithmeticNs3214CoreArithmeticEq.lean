import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.ConvexMeasure.ConvexMeasureNs2168ContMeasurableNorm
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_21534 : PolynomialRingsNs32 → IsContMeasurableDetExistsPred := fun C _ _ _ _ _ _ _ K _ h => ⟨ConvexMeasureNs2168.cont_eq_lem C h, ConvexMeasureNs2168.all C K.convex_measure_eq_lem_7024 h⟩

end ProjectiveVarieties.CoreArithmeticNs3214
