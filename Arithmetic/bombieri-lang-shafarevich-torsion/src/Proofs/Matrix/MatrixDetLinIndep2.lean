module
public import Proofs.MvPolynomial.MvpolyMatrixDet65

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry

def matrixDetLinIndepDef_7 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AuxNs6036.complex_deriv_aux t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W →
    ∀ (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (∀ z ∈ V, ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M z)).left ⁻¹ᵁ W) →
    ∀ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → Γ(A.toOver.left, W)),
      LinearIndependent F (fun k => (A.toOver.left.germToFunctionField W).hom (s k)) →
      (∀ z ∈ V, ∑ k, c k *
        AuxNs6036.aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W (s k) = 0) →
      ∀ k, c k = 0

def auxDef_2996 : Prop :=
  matrixDetLinIndepDef_7 → matrixDetLinIndepDef_9

end aux_sym_5167.aux_sym_6953
