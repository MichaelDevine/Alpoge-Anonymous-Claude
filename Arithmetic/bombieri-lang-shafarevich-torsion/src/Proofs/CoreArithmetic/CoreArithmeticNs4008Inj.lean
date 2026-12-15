import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.SchemesCurves.TSchemesCurvesMem
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790 PolynomialRingsNs410.PolynomialRingsNs458 Polynomial
noncomputable section
namespace CoreArithmeticNs1650.K.CoreArithmeticNs4008

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 (Fin g) → k}
  {φ : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g))} (h : CombinatoricsGraphNs470 E θ) (t : (2 : k) ≠ 0) (s : CombinatoricsGraphNs422 2 θ) (r : MatrixLinearGenNs E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : PolynomialRingsStruct384 (Fin g)} (o : N • ((b : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) - b') = 0) {c : k}
    (e : polynomialRingsDef_1212 4 E θ b = c • polynomialRingsDef_1212 4 E θ b') : (b : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) = b' := by
  obtain ⟨d, e⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1060.polynomial_rings_eq_lem_6078 (SchemesCurvesNs286.T.schemes_curves_prop_lem_650 h.matrixDef_210 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (SchemesCurvesNs286.T.schemes_curves_mem_of_prime_lem_20 h.matrixDef_210 Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end CoreArithmeticNs1650.K.CoreArithmeticNs4008

end
