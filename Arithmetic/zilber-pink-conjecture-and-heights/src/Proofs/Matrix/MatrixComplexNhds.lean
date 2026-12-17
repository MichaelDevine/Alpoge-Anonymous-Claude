module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def matrixComplexNhdsDef_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
      (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), AuxNs1421 τ' →
          aux_sym_534 M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), AuxNs1421 τ'' ∧
            aux_sym_534 M τ'' z' s' r' = aux_sym_534 M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def auxDef_6055 : Prop :=
  complexFinsetEvalDef → matrixComplexFinsetDef → matrixComplexNhdsDef_3 → matrixComplexNhdsDef_6

end aux_sym_5167.aux_sym_6953
