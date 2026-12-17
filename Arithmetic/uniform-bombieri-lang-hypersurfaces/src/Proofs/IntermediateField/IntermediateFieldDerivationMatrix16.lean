import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
namespace AuxNs2186
open IntermediateField GT

def AuxNs2861 : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  aux_sym_9017.AuxNs360 k K → auxDef_13048 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', AuxNs315 D m g ∧ AuxNs315 D m g' ∧ a = g / g'} = ⊤
end AuxNs2186
