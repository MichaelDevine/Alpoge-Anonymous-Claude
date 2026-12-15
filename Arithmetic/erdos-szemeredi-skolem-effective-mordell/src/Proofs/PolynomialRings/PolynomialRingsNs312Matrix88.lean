import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs312
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def matrixDef_88 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * matrixDef_738 τ 0 (fun j => v j + M * k.1 j) *
    matrixDef_738 τ 0 (fun j => v' j + M * k.2 j)

def mvpolyPolySumDef_68 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, matrixDef_88 M τ F v v' k

def mvpolyPolyDef_130 (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def IsMvpolyPolyMatrixEqZeroPred10 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  Siegel τ → (∀ c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M, mvpolyPolyDef_22 τ c P = 0) → ∀ a a' : Fin g → Fin M,
    mvpolyPolySumDef_68 M τ (mvpolyPolyDef_130 P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def abelianHeightsDef_770 (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def MvpolyPolyCardStruct50 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * abelianHeightsDef_770 (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def polynomialRingsDef_120 (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def CombinatoricsGraphNs256 : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), CoreArithmeticNs2522.CombinatoricsGraphNs10 τ → polynomialRingsDef_120 g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (matrixDef_88 M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else matrixDef_88 M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖matrixDef_738 τ 0 v * matrixDef_738 τ 0 v'‖

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs312
