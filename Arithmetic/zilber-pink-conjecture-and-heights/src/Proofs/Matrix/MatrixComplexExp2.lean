module
public import Proofs.Matrix.MatrixComplexDeriv17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexExpDef_22 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (a b c : Fin g → ℤ) : ℂ :=
  if ∀ j, (M : ℤ) ^ 2 ∣ c j - a j - b j then
    ∑' ℓ : Fin g → ℤ, let t : Fin g → ℂ := fun j =>
        (M : ℂ) * ((((c j - a j - b j) / (M : ℤ) ^ 2 : ℤ) : ℂ) + ((e : ℂ) + 2) * ℓ j) +
          (a j : ℂ) / M - (b j : ℂ) / (((e : ℂ) + 1) * M)
      exp (Real.pi * I * ((e : ℂ) + 1) / ((e : ℂ) + 2) * (t ⬝ᵥ Ω *ᵥ t))
  else 0

def matrixComplexSumDef_2 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (e : ℕ) (a b : Fin g → ℤ) (z : Fin g → ℂ),
      matrixComplexExpDef_3 M Ω 1 a z * matrixComplexExpDef_3 M Ω (e + 1) b z =
        ∑ c : Fin g → Fin ((e + 2) * M ^ 2), matrixComplexExpDef_22 M Ω e a b (fun j => (c j : ℤ)) *
          matrixComplexExpDef_3 M Ω (e + 2) (fun j => (c j : ℤ)) z

def matrixComplexSumDef_12 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (e : ℕ) (c : Fin g → Fin ((e + 2) * M ^ 2)),
    ∃ w : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ,
      ∀ c' : Fin g → Fin ((e + 2) * M ^ 2),
        ∑ a, ∑ b, w a b * matrixComplexExpDef_22 M Ω e (fun j => (a j : ℤ)) (fun j => (b j : ℤ))
          (fun j => (c' j : ℤ)) = if c' = c then 1 else 0

def auxDef_13924 : Prop :=
  matrixComplexSumDef_2 → matrixComplexSumDef_12 → matrixComplexCoeffDef_2

end aux_sym_5167.aux_sym_6953
