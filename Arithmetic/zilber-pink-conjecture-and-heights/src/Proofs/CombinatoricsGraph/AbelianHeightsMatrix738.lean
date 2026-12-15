module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixDef_738 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def matrixDef_272 (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def matrixSumMatrixDef_30 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, matrixDef_272 s (fun j => n j + a j) * matrixDef_738 τ z fun j => n j + a j

def matrixDef_814 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, matrixDef_272 s (fun j => u j + M * k j) * matrixDef_738 τ z fun j => u j + M * k j

def matrixDef_900 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) : ℂ :=
  matrixSumMatrixDef_30 s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def matrixSumMatrixDef_2 (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def CombinatoricsGraphNs200 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  Siegel τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def IsCombinatoricsGraphEqPred28 {M : ℕ} (c : CoreArithmeticNs3768 g M) (s : CoreArithmeticNs3768 g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def CombinatoricsGraphNs862 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) : Prop :=
  ∀ s, IsCombinatoricsGraphEqPred28 (σ s) s

def prodMatrixDef_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) : ℂ :=
  ∏ s, matrixDef_668 M τ (σ s)

end Arithmetic2.AbelianHeights
