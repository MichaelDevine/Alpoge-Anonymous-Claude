import Proofs.ArtinGalois.GeneralPositionCutOutIn

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs2042
open MvPolynomial IntermediateField GT
def FewOptimal (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | GeneralType k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → ENat.card (W →ₐ[k] L) ≤ B
def CoreArithmeticNs3692 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds.GeneralPosition.CutOutInWeight δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → FewOptimal (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def FinrankSubmoduleMatrixStruct2 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), GeneralType k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | Regular2 D j g}) ≤ v * j ^ n) →
    FewOptimal (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end UniformPoints2.PolynomialRingsNs2042
