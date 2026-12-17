module
public import Proofs.Scheme.SchemeMatrixDet

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Filter Topology

def complexDerivDef_23 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def matrixDetRingHomDef_20 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AuxNs6036.complex_deriv_aux t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          AuxNs6036.aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W s) z₀ v ≠ 0

def auxDef_11613 : Prop :=
  complexDerivDef_23 → matrixDetRingHomDef_20 → matrixDetRingHomDef_9

end aux_sym_5167.aux_sym_6953
