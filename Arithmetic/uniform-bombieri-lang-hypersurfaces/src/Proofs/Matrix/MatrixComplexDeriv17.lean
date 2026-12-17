module
public import Proofs.MvPolynomial.MvpolyMatrixComplex53

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexExpDef_3 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def matrixComplexDerivDef_14 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (matrixComplexExpDef_3 M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        matrixComplexExpDef_3 M Ω k a (z + matrixComplexDef_85 M Ω m) =
          matrixComplexExpDef_15 M Ω k m z * matrixComplexExpDef_3 M Ω k a z

def matrixComplexDerivDef_7 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * matrixComplexExpDef_3 M Ω k (fun j => (a j : ℤ)) z

def matrixComplexCoeffDef_2 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      matrixComplexExpDef_3 M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (matrixComplexExpDef_3 M Ω 1 (fun j => (a j : ℤ)) z *
          matrixComplexExpDef_3 M Ω (e + 1) (fun j => (b j : ℤ)) z)

def auxDef_849 : Prop :=
  matrixComplexDerivDef_14 → matrixComplexDerivDef_7 → matrixComplexCoeffDef_2 →
    matrixComplexDerivDef_12

end aux_sym_5167.aux_sym_6953
