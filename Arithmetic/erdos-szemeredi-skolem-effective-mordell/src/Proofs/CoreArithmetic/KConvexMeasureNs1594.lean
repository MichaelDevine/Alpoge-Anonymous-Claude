import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev ConvexMeasureNs1594 (L : AlgClosureLoc10) (n : Type) := CoreArithmeticNs92 L →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)

def MatrixLinearNs44 {L : AlgClosureLoc10} (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers) (Φ : ConvexMeasureNs1594 L n) : Prop :=
  ∀ τ (a a' : PolynomialRingsStruct384 n), Φ τ a = a' → ∃ c : AlgebraicNumbers, c ≠ 0 ∧ (fun b => τ.1 (polynomialRingsDef_1212 4 E θ a b)) = c • polynomialRingsDef_1212 4 E θ a'

end CoreArithmeticNs1650.K

end
