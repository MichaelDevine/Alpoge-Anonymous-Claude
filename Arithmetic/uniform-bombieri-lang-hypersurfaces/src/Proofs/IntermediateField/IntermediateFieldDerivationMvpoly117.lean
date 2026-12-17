import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

set_option autoImplicit false
namespace AuxNs2186.AuxNs6091
open MvPolynomial IntermediateField GT
def AuxNs1384 (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | auxDef_13048 k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], auxDef_13048 k W → ENat.card (W →ₐ[k] L) ≤ B
def AuxNs6373 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), aux_sym_9017.AuxStruct27.AuxNs200 δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → AuxNs1384 (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def derivationMatrixFinrankDef : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), auxDef_13048 k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | AuxNs315 D j g}) ≤ v * j ^ n) →
    AuxNs1384 (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end AuxNs2186.AuxNs6091
