module
public import Proofs.MvPolynomial.MvpolyMatrixDet65

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry

def complexDerivDistDef_15 : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def matrixDetRingHomDef_14 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AuxNs6036.complex_deriv_aux t u →
    N.det ≠ 0 →
    ∀ f : A.auxDef_212, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M w)).left ⁻¹ᵁ W →
          b w * AuxNs6036.aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M w)).left W s = a w

def auxDef_2305 : Prop := matrixDetRingHomDef_13 → matrixDetRingHomDef_14

def auxDef_364 : Prop :=
  matrixDetRingHomDef_13 → matrixDetRingHomDef_14 → complexDerivDistDef_15 →
    matrixDetRingHomDef_17

end aux_sym_5167.aux_sym_6953
