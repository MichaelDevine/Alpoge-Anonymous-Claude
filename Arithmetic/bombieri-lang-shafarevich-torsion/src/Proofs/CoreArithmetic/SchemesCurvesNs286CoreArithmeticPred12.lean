import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace SchemesCurvesNs286

open ArtinGaloisNs790 Height PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def IsCoreArithmeticPropPred12 {k : Type} [Field k] (E : ℚ → k) (θ : PolynomialRingsStruct384 n → k) (g : k → k) (N : ℕ)
    (U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n) : Prop :=
  (∀ l ∈ MatrixLinearNs2444 n, U l ∈ MatrixLinearNs2444 n) ∧ ∀ a, N • a ∈ MatrixLinearNs2444 n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ MatrixLinearNs2444 n → g (E (IsMatrixSumEqPred2 a b)) = E (IsMatrixSumEqPred2 (U a) (U b))

end

end SchemesCurvesNs286
