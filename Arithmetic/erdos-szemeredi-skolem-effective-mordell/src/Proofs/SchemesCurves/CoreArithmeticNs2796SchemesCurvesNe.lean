import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.SchemesCurves.CoreArithmeticNs2796CoreArithmeticNs2664

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem schemes_curves_ne_zero_lem_120 (h : CoreArithmeticNs1276 A X π) (a) : ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
