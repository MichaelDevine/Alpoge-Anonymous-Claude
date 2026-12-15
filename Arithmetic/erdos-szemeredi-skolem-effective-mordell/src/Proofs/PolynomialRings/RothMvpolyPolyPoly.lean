module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Proofs.PolynomialRings.RothMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def mvpolyPolyPolyDef_4 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := mvpolyPolySuppDef_96 d f * X 0 * X 1

def IsPolynomialRingsEqPred1270 : Prop := ∀ D t : ℕ, IsMvpolyPolySqrtLePred (polynomialRingsDef_792 D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def IsPolyIrredNatDegLePred : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    WittSubspaceNs82 (d + 2) (mvpolyPolyPolyDef_4 d f) ∧ PolynomialRingsNs2010 (mvpolyPolyPolyDef_4 d f) = coefficientNorm f

def IsPadicNormLogPrimeNeZeroPred : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    logSumDef_20 S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end Arithmetic2.Roth
