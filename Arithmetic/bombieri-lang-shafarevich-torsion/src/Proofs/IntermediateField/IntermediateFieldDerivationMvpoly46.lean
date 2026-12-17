import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxStruct27
open MvPolynomial IntermediateField AuxNs5946 GT

def aux_sym_388 : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  AuxNs360 k K → auxDef_13048 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', AuxNs315 D m g ∧ AuxNs315 D m g' ∧ a = g / g'} = ⊤
def AuxNs5666 : Prop := intermediateFieldDef_9 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 B Z ∧ ∀ e, ¬ AuxNs4911 e Z

end aux_sym_9017.AuxStruct27
