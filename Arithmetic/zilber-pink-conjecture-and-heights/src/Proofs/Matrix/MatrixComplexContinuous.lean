module

public import Proofs.Matrix.MatrixComplexEventually3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

def matrixComplexContinuousDef_5 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ →
      ∃ (ε : aux_sym_10374 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | AuxNs1421 τ} ∧
        ContinuousOn h {x | AuxNs1421 x.1} ∧
        ∀ τ, AuxNs1421 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * aux_sym_3667 M τ z c

def auxDef_9293 : Prop :=
  matrixComplexDef_192 → matrixComplexDef_118 → matrixComplexDerivDef_8 → matrixComplexContinuousDef_4 →
    matrixComplexDerivDef_30 → matrixComplexDef_117 → matrixComplexDef_80 →
    matrixComplexContinuousDef_5 → matrixComplexDef_154 → matrixComplexEventuallyDef_4

end aux_sym_5167.aux_sym_6953
