module
public import Proofs.Matrix.MatrixComplexExp6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexNormDef_8 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (aux_sym_10374 g M))
      (e' : Equiv.Perm (aux_sym_10374 g 2)), AuxNs1503 c τ' ∧ 0 < μ ∧
      (∀ a s, auxDef_11568 a s → auxDef_11568 (e a) (e' s)) ∧
      (∀ a, ‖matrixComplexDef_138 M τ a‖ = μ * ‖matrixComplexDef_138 M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖auxDef_8630 M τ f‖ = μ ^ auxDef_4242 g * ‖auxDef_8630 M τ' (e ∘ f)‖

def mvpolyMatrixComplexDef_20 (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (aux_sym_10374 g M) ℚ),
    P.IsHomogeneous (auxDef_4242 g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ‖MvPolynomial.aeval (matrixComplexDef_138 M τ) P‖ ≤ C * ‖auxDef_8630 M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        MvPolynomial.aeval (matrixComplexDef_138 M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (auxDef_8630 M τ) (Q (m - j)) * MvPolynomial.aeval (matrixComplexDef_138 M τ) P ^ j = 0

def auxDef_5906 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → mvpolyMatrixComplexDef_20 g M

end aux_sym_5167.aux_sym_6953
