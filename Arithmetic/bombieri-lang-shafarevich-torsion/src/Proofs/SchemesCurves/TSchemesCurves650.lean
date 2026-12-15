import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.WittSubspace.TWittSubspace234
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.PolynomialRings.TMatrixLinearNs1270
import Proofs.WittSubspace.TAbelianHeightsNs22

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace SchemesCurvesNs448

section
open MvPolynomial PolynomialRingsNs458

end

open PolynomialRingsNs1402

end SchemesCurvesNs448

open SchemesCurvesNs448

theorem schemes_curves_prop_lem_650 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : PolynomialRingsStruct384 (Fin g) → k} (h : PolynomialRingsNs1700 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : CombinatoricsGraphNs422 r θ) : MvpolyPolyWeightedHomogStruct8 r (polynomialRingsDef_1212 (r ^ 2) E θ) := witt_subspace_prop_lem_234 h hr h₀ hs

end SchemesCurvesNs286.T
