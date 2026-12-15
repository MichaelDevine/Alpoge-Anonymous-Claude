import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def matrixDef_726 (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) r) : ℂ := CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b))

def IsAbsExistsPred236 (g r : ℕ) : Set (MatrixLinearNs1568 (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), MatrixLinearNs1282 Ω ∧ c ≠ 0 ∧ y = c • matrixDef_726 r Ω}

structure CoreArithmeticNs2062 (M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (MatrixLinearNs1568 (Fin g) r)) (ε : MatrixLinearNs1568 (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (polynomialRingsDef_1072 b' - polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 _ → 4 • (polynomialRingsDef_1072 (π b') - polynomialRingsDef_1072 (π b)) ∈ MatrixLinearNs2444 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ IsAbsExistsPred236 g r, M y ∈ IsAbsExistsPred236 g r

def MatrixLinearNs380 (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  MatrixLinearNs1282 Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def ConvexMeasureNs1340 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := MatrixLinearNs380 (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def CoreArithmeticNs1678 (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, MatrixLinearNs1282 Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev PolynomialRingsNs8 (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def matrix_linear_le_lem_2338 (u : PolynomialRingsNs8 g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def combinatoricsGraphDef_36 (r : ℕ) (u : PolynomialRingsNs8 g) : MatrixLinearNs1568 (Fin g) r → ℂ := Complex.exp u.1 • matrixDef_726 r (matrix_linear_le_lem_2338 u)

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
