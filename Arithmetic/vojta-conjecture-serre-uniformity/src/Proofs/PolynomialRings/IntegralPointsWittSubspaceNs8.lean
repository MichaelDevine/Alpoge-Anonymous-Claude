import Proofs.WittSubspace.DCoreArithmeticNs626
import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.PolynomialRings.IntegralPointsCoreArithmeticNs448

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 IsDedekindDomain
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (wittPrimeDef_4 wittPrimeDef_28 polynomialRingsDef_92)

section
variable {R : Type} [CommRing R]
structure WittSubspaceNs8 (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def norm_integral_eq_of_measurable_lem (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def mvpolyPolyDef_1266 (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def rho (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (mvpolyPolyDef_1266 a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure Data2 {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : WittSubspaceNs8 a N G
  ne : norm_integral_eq_of_measurable_lem G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ norm_integral_eq_of_measurable_lem G (derivative G) → h ∣ norm_integral_eq_of_measurable_lem G ((l : K[X][X]) * derivative G - D.matrix_det_sum_eq_lem G) →
    h.natDegree + N < (norm_integral_eq_of_measurable_lem G (derivative G)).natDegree

def MatrixLinearNs1090 (a N : ℕ) : ℕ := 16 * a * N ^ 2
def polynomial_rings_ne_zero_lem_12 (a N : ℕ) : ℕ := MatrixLinearNs1090 a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def matrixDef_200 (a N : ℕ) : ℕ := MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N
def polynomialRingsDef_192 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def IsWittPrimePropPred (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (AlgClosureLoc6 p))[X][X]) (m0 : WittVector p (AlgClosureLoc6 p))
    (ζ : Fin 5 → WittVector p (AlgClosureLoc6 p)) : Prop :=
  ∃ P : CoreArithmeticNs16 (AlgClosureLoc6 p) wittPrimeDef_4, P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 (polynomialRingsDef_192 a N) ∧ P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) (wt a N) (matrixDef_200 a N) ∧
    P ∈ (Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (AlgClosureLoc6 p) (MvPolynomial.X 0) ^ (matrixDef_200 a N + 1)} ⊔
        submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 (polynomialRingsDef_192 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_4 (AlgClosureLoc6 p)) (rho a N G m0 q))) *
      IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 (polynomialRingsDef_192 a N) ∧
    ev (AlgClosureLoc6 p) wittPrimeDef_4 ζ P ≠ 0

structure CoreArithmeticNs3170 (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (AlgClosureLoc6 p))[X][X]) (m0 : WittVector p (AlgClosureLoc6 p))
    (ζ : Fin 5 → WittVector p (AlgClosureLoc6 p)) : Prop where
  shape : WittSubspaceNs8 a N G
  data : Data2 a N l (G.map (mapRingHom wittPrimeDef_28))
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (G.map (mapRingHom (wittPrimeDef_28 (p := p) (K := AlgClosureLoc6 p))))
  matrix_linear_eq_lem_10600 : (norm_integral_eq_of_measurable_lem (G.map (mapRingHom wittPrimeDef_28)) (derivative (G.map (mapRingHom wittPrimeDef_28)))).eval
    (wittPrimeDef_28 (ζ 0) / wittPrimeDef_28 (ζ 2) ^ (2 * N)) ≠ 0
  x0 : wittPrimeDef_28 (ζ 0) ≠ 0
  polynomial_rings_lt_lem_158 : wittPrimeDef_28 (ζ 2) ≠ 0
  m0' : wittPrimeDef_28 m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (rho a N G m0 q) = 0

def IsWittMvpolyPolyLtPred18 : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], polynomialRingsDef_192 a N < p →
  ∀ (G : (WittVector p (AlgClosureLoc6 p))[X][X]) (m0 : WittVector p (AlgClosureLoc6 p)) (ζ : Fin 5 → WittVector p (AlgClosureLoc6 p)),
    CoreArithmeticNs3170 a N l p G m0 ζ → IsWittPrimePropPred a N p G m0 ζ

def polynomialRingsDef_30 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.hU_2 (G.coeff i)

def ZetaLSeriesNs : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → Data2 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.linearRecurrenceDef_156 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + polynomialRingsDef_30 G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def IsMatrixLinearEqPred1454 : Prop := IsWittMvpolyPolyLtPred18 → ZetaLSeriesNs

end Arithmetic2.IntegralPoints
