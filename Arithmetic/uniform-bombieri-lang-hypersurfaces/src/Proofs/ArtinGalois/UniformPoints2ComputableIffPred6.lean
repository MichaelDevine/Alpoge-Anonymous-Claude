import Proofs.PolynomialRings.UniformPoints2CoreArithmeticNs172

set_option autoImplicit false
namespace UniformPoints2
open MvPolynomial IntermediateField

def IsComputableIffPred6 (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def IsNcardAbsLePred36 : Prop := IsComputableIffPred6 fun σ B k L _ _ _ => {W : IntermediateField k L | CoreArithmeticNs172 σ k W}.encard ≤ B
def PolynomialRingsNs4 : Prop := IsComputableIffPred6 fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], CoreArithmeticNs172 σ k W → ENat.card (W →ₐ[k] L) ≤ B
end UniformPoints2
