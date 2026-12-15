import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def MatrixLinearNs120 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def cont_eq_lem (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def matrix_linear_le_lem_12 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def matrixDef_806 (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def IsPolyDiscrNatDegExistsPred : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (discrDef_12 τ)

def IsPolyIffPred : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ IsPolynomialRingsExistsPred266 N x y

def IsComplexAnalyticMemPred12 : Prop := IsPolyDiscrNatDegExistsPred ∧ IsPolyIffPred

def IsMatrixDetExistsPred18 : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, MatrixLinearNs120 g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * matrix_linear_le_lem_12 g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def IsMatrixDetMemPred4 : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ MatrixLinearNs4 → IsDetMatrixLtPred g z w →
    IsPolynomialRingsExistsPred266 (g.det / (cont_eq_lem g : ℤ) ^ 2).toNat (artinGaloisDef_834 z) (artinGaloisDef_834 w)

def IsMatrixDetExistsPred30 : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ MatrixLinearNs4 → w ∈ MatrixLinearNs4 → IsPolynomialRingsExistsPred266 N (artinGaloisDef_834 z) (artinGaloisDef_834 w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, MatrixLinearNs120 g ∧ g.det = (N : ℤ) ∧ IsDetMatrixLtPred g z w

def IsMatrixLinearEqPred152 : Prop := IsMatrixDetMemPred4 ∧ IsMatrixDetExistsPred30

def IsMatrixLinearEqPred898 : Prop := ∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 N y x

def IsMatrixLinearExistsPred260 : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 M y w → ∃ K : ℕ, IsPolynomialRingsExistsPred266 K x w

def IsMatrixLinearIffPred114 : Prop := ∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → (IsCM x ↔ IsCM y)

def IsMatrixLinearEqPred1368 : Prop := IsMatrixLinearEqPred898 ∧ IsMatrixLinearExistsPred260 ∧ IsMatrixLinearIffPred114

def IsDetAbsNeZeroPred : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ MatrixLinearNs4 → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      IsDetMatrixLtPred (matrixDef_806 a b c κ) τ τ ∧ MatrixLinearNs120 (matrixDef_806 a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((matrixDef_806 a b c κ).det : ℝ) ∧
          (matrixDef_806 a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def IsMatrixLinearIffPred146 : Prop := ∀ x : ℂ, IsCM x ↔ ∃ N : ℕ, 2 ≤ N ∧ IsPolynomialRingsExistsPred266 N x x

def IsMatrixLinearIffPred60 : Prop :=
  ∀ x : ℂ, IsCM x ↔ ∃ L : PeriodPair, PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def IsMatrixLinearEqPred882 : Prop := IsDetAbsNeZeroPred ∧ IsMatrixLinearIffPred146 ∧ IsMatrixLinearIffPred60

def IsMatrixLinearEqPred602 : Prop := IsMatrixDetExistsPred18 ∧ IsMatrixLinearEqPred152 ∧ IsMatrixLinearEqPred1368 ∧ IsMatrixLinearEqPred882

def IsMatrixEqPred72 : Prop := PolynomialRingsNs360.P.ConvexMeasureNs1344 ∧ PolynomialRingsNs360.P.CoreArithmeticNs820 ∧ PolynomialRingsNs360.P.CoreArithmeticNs2978 ∧ IsComplexAnalyticMemPred12 ∧ IsMatrixLinearEqPred602

theorem matrix_eq_lem_898 : MatrixLinearNs120 (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem matrix_det_eq_lem_122 : cont_eq_lem (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [cont_eq_lem]

theorem matrix_det_eq_lem_134 (N : ℤ) : (matrix_linear_le_lem_12 N).det = N := by
  simp [matrix_linear_le_lem_12, Matrix.det_fin_two_of]

theorem matrix_det_eq_lem_234 (a b c κ : ℤ) : (matrixDef_806 a b c κ).det = κ * (κ + b) + a * c := by
  simp [matrixDef_806, Matrix.det_fin_two_of]
  ring

theorem det_eq_lem_80 : (matrixDef_806 1 0 1 1).det = 2 := by
  rw [matrix_det_eq_lem_234]; norm_num

theorem matrix_linear_eq_lem_8546 : IsDetMatrixLtPred (matrixDef_806 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [det_eq_lem_80]; norm_num, ?_⟩
  simp [matrixDef_806]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end PolynomialRingsNs360.J
