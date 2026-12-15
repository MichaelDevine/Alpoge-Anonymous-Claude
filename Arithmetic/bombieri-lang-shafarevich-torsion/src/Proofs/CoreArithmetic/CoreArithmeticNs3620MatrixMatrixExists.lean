import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
open SchemesCurvesNs36 NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsMatrixMatrixExistsPred6 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : PolynomialRingsStruct384 n → PolynomialRingsStruct384 n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, convex_measure_exists_lem_240 Ω' (linear_recurrence_eq_of_computable_lem (φ a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)

end

end CoreArithmeticNs3620
