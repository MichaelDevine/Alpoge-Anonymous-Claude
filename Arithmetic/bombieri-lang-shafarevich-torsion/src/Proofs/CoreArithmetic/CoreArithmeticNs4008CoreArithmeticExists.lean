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
import Proofs.CombinatoricsGraph.KCombinatoricsGraphExists

set_option linter.unusedSectionVars false
open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790 PolynomialRingsNs410.PolynomialRingsNs458 Polynomial
noncomputable section
namespace CoreArithmeticNs1650.K.CoreArithmeticNs4008

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k}
  {u u' φ : AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {m m' q : ℕ}
variable (h : CombinatoricsGraphNs470 E θ) (t : (2 : k) ≠ 0) (s : CombinatoricsGraphNs422 2 θ)
include h
include s

theorem core_arithmetic_exists_lem_62 (a : PolynomialRingsStruct384 n) : ∃ i, polynomialRingsDef_1212 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := combinatorics_graph_exists_lem_46 E (combinatorics_graph_mem_lem_358 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.matrixDef_210 (4 • a)).symm.trans_ne (mul_ne_zero (convex_measure_ne_zero_lem_100 h.matrixDef_210 _) o))⟩

include t
end CoreArithmeticNs1650.K.CoreArithmeticNs4008

end
