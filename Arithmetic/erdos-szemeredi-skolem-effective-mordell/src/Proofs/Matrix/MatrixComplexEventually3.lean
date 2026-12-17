module

public import Proofs.Matrix.MatrixComplexNhds
public import Proofs.Matrix.MatrixComplex3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def matrixComplexNhdsDef_7 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, matrixComplexDef_138 M τ c ≠ 0) → (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), aux_sym_534 M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def matrixComplexContinuousDef_3 : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | AuxNs1421 p.1}

def matrixComplexNhdsDef_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
      (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, AuxNs1421 p.1) ∧ ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), AuxNs1421 τ' →
            aux_sym_534 M τ' z s r ∈ O →
            ∃ p ∈ K, aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 = aux_sym_534 M τ' z s r

def matrixComplexEventuallyDef_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
      (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, AuxNs1421 p.1 →
        aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixComplexDef_45 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, AuxNs1421 q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), AuxNs1421 τ'' ∧
            aux_sym_534 M τ'' z' s' r' = aux_sym_534 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def auxDef_677 : Prop :=
  matrixComplexContinuousDef_3 → matrixComplexNhdsDef_4 → matrixComplexEventuallyDef_4 →
    matrixComplexNhdsDef_3

def auxDef_3072 : Prop :=
  matrixComplexDef_142 → matrixComplexDef_125 → matrixComplexDef_117 → matrixComplexNhdsDef_3

end aux_sym_5167.aux_sym_6953
