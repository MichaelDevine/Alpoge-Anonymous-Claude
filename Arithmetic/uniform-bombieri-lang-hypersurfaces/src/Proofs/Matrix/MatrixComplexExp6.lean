module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def aux_sym_8395 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def auxDef_3497 (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def matrixComplexMultisetDef_5 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, auxDef_3497 s (fun j => n j + a j) * aux_sym_8395 τ z fun j => n j + a j

def matrixComplexMultisetDef_4 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, auxDef_3497 s (fun j => u j + M * k j) * aux_sym_8395 τ z fun j => u j + M * k j

def matrixComplexMultisetDef_6 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) : ℂ :=
  matrixComplexMultisetDef_5 s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def matrixComplexSumDef_3 (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def AuxNs1503 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  AuxNs1421 τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def auxDef_11568 {M : ℕ} (c : aux_sym_10374 g M) (s : aux_sym_10374 g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def AuxNs5505 {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) : Prop :=
  ∀ s, auxDef_11568 (σ s) s

def matrixComplexProdDef_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) : ℂ :=
  ∏ s, matrixComplexDef_138 M τ (σ s)

end aux_sym_5167.aux_sym_6953
