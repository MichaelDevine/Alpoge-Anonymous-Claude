import Proofs.NumberField.NumberFieldMvpolyMatrix23
import Proofs.Matrix.MatrixComplexNorm

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1032
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def matrixComplexDef_15 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * aux_sym_8395 τ 0 (fun j => v j + M * k.1 j) *
    aux_sym_8395 τ 0 (fun j => v' j + M * k.2 j)

def sumDef_153 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, matrixComplexDef_15 M τ F v v' k

def mvpolyComplexEvalDef_4 (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def mvpolyMatrixComplexDef_40 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  AuxNs1421 τ → (∀ c : aux_sym_10374 g M × aux_sym_10374 g M, mvpolyMatrixComplexDef τ c P = 0) → ∀ a a' : Fin g → Fin M,
    sumDef_153 M τ (mvpolyComplexEvalDef_4 P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def aux_sym_9927 (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def mvpolyComplexNormDef_10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * aux_sym_9927 (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def auxDef_1188 (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def AuxNs1872 : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), AuxNs4304.AuxNs143 τ → auxDef_1188 g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (matrixComplexDef_15 M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else matrixComplexDef_15 M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖aux_sym_8395 τ 0 v * aux_sym_8395 τ 0 v'‖

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1032
