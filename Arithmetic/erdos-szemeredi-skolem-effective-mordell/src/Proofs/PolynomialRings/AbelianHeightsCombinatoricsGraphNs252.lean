module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Real

variable {g : ℕ}

def CombinatoricsGraphNs252 (c C : ℝ) (Y : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  Y.IsSymm ∧ (∀ i j, |Y i j| ≤ C * min (Y i i) (Y j j)) ∧
    (∀ x : Fin g → ℝ, c * ∑ i, Y i i * x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧ ∀ i, c ≤ Y i i

def matrixDef_408 (w : Fin g → ℝ) (N : ℝ) (k : Fin g → ℤ) : Fin g → ℝ :=
  fun i => w i + N * k i

def IsMatrixAbsSumLePred2 : Prop :=
  ∀ (g : ℕ) (c C R N : ℝ) (Y : Matrix (Fin g) (Fin g) ℝ) (w : Fin g → ℝ) (k : Fin g → ℤ),
    0 < c → 0 ≤ N → CombinatoricsGraphNs252 c C Y → (∀ i, |w i| ≤ R) →
      N * (N - 2 * g * C * R / c) * ((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) ≤
          matrixDef_408 w N k ⬝ᵥ Y *ᵥ matrixDef_408 w N k - w ⬝ᵥ Y *ᵥ w ∧
        c ^ 2 * ∑ i, (k i : ℝ) ^ 2 ≤ (fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)

def IsAbsSumExistsPred16 : Prop :=
  ∀ g d : ℕ, ∃ K : ℝ, ∀ t A : ℝ, 1 ≤ t → 1 ≤ A →
    Summable (fun k : Fin g → ℤ =>
        (A * (1 + ∑ i, |(k i : ℝ)|)) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2)) ∧
      ∑' k : Fin g → ℤ, (if k = 0 then 0 else
          (A * (1 + ∑ i, |(k i : ℝ)|)) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2)) ≤
        K * A ^ d * exp (-t)

def IsMvpolyPolyMatrixExistsPred36 : Prop :=
  ∀ (g d : ℕ) (c C R : ℝ), 0 < c → ∃ N₀ K κ : ℝ, 0 < κ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (Y : Matrix (Fin g) (Fin g) ℝ), CombinatoricsGraphNs252 c C Y → ∀ w : Fin g → ℝ, (∀ i, |w i| ≤ R) →
      ∀ P : MvPolynomial (Fin g) ℂ, P.totalDegree ≤ d →
        Summable (fun k : Fin g → ℤ =>
            ‖MvPolynomial.eval (fun i => (matrixDef_408 w N k i : ℂ)) P‖ *
              exp (-π * (matrixDef_408 w N k ⬝ᵥ Y *ᵥ matrixDef_408 w N k))) ∧
          ∑' k : Fin g → ℤ, (if k = 0 then 0 else
              ‖MvPolynomial.eval (fun i => (matrixDef_408 w N k i : ℂ)) P‖ *
                exp (-π * (matrixDef_408 w N k ⬝ᵥ Y *ᵥ matrixDef_408 w N k))) ≤
            K * (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-κ * N) * exp (-π * (w ⬝ᵥ Y *ᵥ w))

def IsPolynomialRingsEqPred656 : Prop :=
  IsMatrixAbsSumLePred2 → IsAbsSumExistsPred16 → IsMvpolyPolyMatrixExistsPred36

def IsMvpolyPolyMatrixExistsPred112 : Prop :=
  ∀ (g d : ℕ) (c C R : ℝ), 0 < c → ∃ N₀ K κ : ℝ, 0 < κ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (Y : Matrix (Fin g) (Fin g) ℝ), CombinatoricsGraphNs252 c C Y → ∀ u y : Fin g → ℝ,
      (∀ i, |u i| ≤ R) → (∀ i, |(Y⁻¹ *ᵥ y) i| ≤ R) →
      ∀ P : MvPolynomial (Fin g) ℂ, P.totalDegree ≤ d →
        Summable (fun k : Fin g → ℤ =>
            ‖MvPolynomial.eval (fun i => (matrixDef_408 u N k i : ℂ)) P‖ *
              exp (-π * (matrixDef_408 u N k ⬝ᵥ Y *ᵥ matrixDef_408 u N k) -
                2 * π * (matrixDef_408 u N k ⬝ᵥ y))) ∧
          ∑' k : Fin g → ℤ, (if k = 0 then 0 else
              ‖MvPolynomial.eval (fun i => (matrixDef_408 u N k i : ℂ)) P‖ *
                exp (-π * (matrixDef_408 u N k ⬝ᵥ Y *ᵥ matrixDef_408 u N k) -
                  2 * π * (matrixDef_408 u N k ⬝ᵥ y))) ≤
            K * (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-κ * N) *
              exp (-π * (u ⬝ᵥ Y *ᵥ u) - 2 * π * (u ⬝ᵥ y))

def IsPolynomialRingsEqPred604 : Prop := IsMvpolyPolyMatrixExistsPred36 → IsMvpolyPolyMatrixExistsPred112

end Arithmetic2.AbelianHeights
