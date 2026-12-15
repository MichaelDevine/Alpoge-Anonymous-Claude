module
public import Proofs.MatrixLinear.CoreArithmeticNs3454DefsCombinatoricsGraphNs10
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.ArtinGalois.CoreArithmeticNs3454PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField Arithmetic2.V
open Corollaries.Curves (MatrixLinearNs232)

def ArtinGaloisStruct140 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, LinearRecurrenceNs k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def TensorLiouvilleNs114 : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def PolynomialRingsPointNs4 : Prop := ArtinGaloisStruct140 → TensorLiouvilleNs114 → CombinatoricsGraphNs30

def ArtinGaloisNs2848 : Prop := ArtinGaloisNs2542 → ArtinGaloisNs1610 → ArtinGaloisNs2790 → ArtinGaloisNs1676 → ArtinGaloisStruct140

end Arithmetic2.CoreArithmeticNs3454
