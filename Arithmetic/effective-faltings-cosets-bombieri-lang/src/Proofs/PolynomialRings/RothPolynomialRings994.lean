module
public import Proofs.CoreArithmetic.Arithmetic2Mono
public import Proofs.PolynomialRings.RothPolynomialRingsEqPart4
public import Proofs.CoreArithmetic.RothPoly66

@[expose] public section

namespace Arithmetic2.Roth

def polynomialRingsDef_994 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def polynomialRingsDef_496 (δ n : ℕ) : ℕ := (δ + polynomialRingsDef_994 δ n + 2) ^ 8
def polynomialRingsDef_144 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (polynomialRingsDef_496 δ n) + 1
def polynomialRingsDef_852 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (polynomialRingsDef_496 δ n) + 1
def polynomialRingsDef_488 (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def polynomialRingsDef_332 (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def mvpolyPolyDef_854 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end Arithmetic2.Roth

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def mvpolyPolyMvpolyDef_88 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def IsPolynomialRingsExistsPred342 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def matrixMatrixDef_34 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y]

def IsMvpolyPolyPropPred70 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k (fun j => aeval (threeSiteGhzOrWittVar p (fun _ : Fin 3 => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyMvpolyDef_88 Φ j)) τ
      (fun _ => γ) (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsPolynomialRingsExistsPred342 i σ j f)) ^ K) 1,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 3 => 2) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (matrixMatrixDef_34 Φ x y)) F ≠ 0

def IsMvpolyPolyLogExistsPred (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ artinGaloisDef D ≤ k * (1 + Real.log (PolynomialRingsNs2010 Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → IsMvpolyPolyPropPred70 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def IsPolynomialRingsLePred182 (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (mvpolyPolySqrtDef a b δ + 1 / ((n : ℝ) + 1))

def IsPolynomialRingsExistsPred276 : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - mvpolyPolySqrtDef a b δ →
    ∃ (K : ℕ) (e μ : ℝ), IsPolynomialRingsLePred182 a b δ n (polynomialRingsDef_496 δ n) K e μ ∧ IsMvpolyPolyLogExistsPred a b δ (polynomialRingsDef_496 δ n) K e μ

def IsMvpolyPolyLePred72 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → IsPolynomialRingsLePred182 a b δ n k K e μ →
    IsMvpolyPolyLogExistsPred a b δ k K e μ → PolynomialRingsNs32 (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ConvexMeasureNs48 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def IsPolynomialRingsEqPred116 : Prop := IsMvpolyPolyExistsPred10 → IsPolySqrtExistsPred
def IsPolynomialRingsEqPred742 : Prop := IsPolySqrtExistsPred → IsSqrtExistsPred6
def IsPolynomialRingsEqPred420 : Prop := IsMvpolyPolyExistsPred10 → IsSqrtExistsPred16
def IsSqrtLePred8 : Prop :=
  ∀ β MatrixLinearNs766 : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → IsAbsNeZeroPred78 β MatrixLinearNs766 → IsAbsNeZeroPred60 β MatrixLinearNs766 ∧ IsAbsNeZeroPred30 β MatrixLinearNs766
def IsPolynomialRingsEqPred1628 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred78 C0 C1 → IsSqrtLePred10 (polynomialRingsDef_488 C0) (polynomialRingsDef_332 C1)
def IsPolynomialRingsEqPred1142 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred78 C0 C1 → IsSqrtLePred2 (mvpolyPolyDef_854 C0 C1)

end Arithmetic2.Roth
