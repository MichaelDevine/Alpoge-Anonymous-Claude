import Proofs.Galois.GaloisIntermediateFieldValuationExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.AuxStruct217
open MvPolynomial IntermediateField Filter AuxNs
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : AuxStruct217 k) {Ω : Type} [Field Ω] [Algebra k Ω]

def aux_sym_92 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), aux_sym_79 Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.aux_sym_4696 y)}
