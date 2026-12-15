import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs2322

set_option autoImplicit false
namespace UniformPoints2
open IntermediateField GT

def ExplicitConstantsForm : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds.CoreArithmeticNs184 k K → GeneralType k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
end UniformPoints2
