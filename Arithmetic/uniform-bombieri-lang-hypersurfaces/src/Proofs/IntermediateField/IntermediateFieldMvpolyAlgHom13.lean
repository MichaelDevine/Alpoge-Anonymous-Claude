import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly24

set_option autoImplicit false
namespace AuxNs2186
open MvPolynomial IntermediateField

def computableAevalEvalDef (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → aux_sym_9017.AuxStruct27.AuxNs200 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def auxDef_13971 : Prop := computableAevalEvalDef fun σ B k L _ _ _ => {W : IntermediateField k L | AuxNs345 σ k W}.encard ≤ B
def AuxNs8 : Prop := computableAevalEvalDef fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], AuxNs345 σ k W → ENat.card (W →ₐ[k] L) ≤ B
end AuxNs2186
