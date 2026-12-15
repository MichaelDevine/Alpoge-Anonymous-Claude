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
import Proofs.PolynomialRings.PolynomialRingsNs1060PolynomialRingsEq

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem schemes_curves_mem_of_prime_lem_20 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : PolynomialRingsStruct384 (Fin g) → k} (h : PolynomialRingsNs1700 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : CombinatoricsGraphNs422 r θ) (he : MatrixLinearGenNs E) {a : PolynomialRingsStruct384 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ MatrixLinearNs2444 _) {c : k}
    (hc : polynomialRingsDef_1212 (r ^ 2) E θ a = c • polynomialRingsDef_1212 (r ^ 2) E θ 0) : a ∈ MatrixLinearNs2444 _ :=
  PolynomialRingsNs1060.inj h hr h₀ hs he hm ha hc

end SchemesCurvesNs286.T
