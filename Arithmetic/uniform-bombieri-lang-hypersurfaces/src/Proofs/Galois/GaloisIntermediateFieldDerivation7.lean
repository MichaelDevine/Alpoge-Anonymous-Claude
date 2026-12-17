import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
namespace AuxNs2186
open IntermediateField GT

def AuxNs123 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k N : Type) [Field k] [CharZero k] [Field N] [Algebra k N] (K : IntermediateField k N) [IsGalois K N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), aux_sym_9017.AuxNs360 k N → auxDef_13048 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ i, z i ∈ K) →
    adjoin k {a | ∃ g ∈ K, ∃ g' ∈ K, AuxNs315 D m g ∧ AuxNs315 D m g' ∧ a = g / g'} = K
def auxDef_3283 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n : ℕ) (v : ℝ) (k N : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field N] [Algebra k N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), auxDef_13048 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | AuxNs315 D j g}) : ℝ) ≤ v * j ^ n) → Finite (N ≃ₐ[k] N) ∧ (Nat.card (N ≃ₐ[k] N) : ℝ) ≤ G n * v
end AuxNs2186
