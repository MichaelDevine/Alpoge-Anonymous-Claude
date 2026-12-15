import Proofs.ArtinGalois.ProjectiveHeightsMvpolyPolyLt

namespace Arithmetic2.ProjectiveHeights

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def IsMatrixDetExistsPred76 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def ArtinGaloisStruct210 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ IsMatrixDetExistsPred76 D m g ∧ ∀ i, IsMatrixDetExistsPred76 D m (g * z i)

def Birational (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    ArtinGaloisStruct210 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', IsMatrixDetExistsPred76 D (m₀ n) g ∧ IsMatrixDetExistsPred76 D (m₀ n) g' ∧ a = g / g'} = ⊤

def IsPolynomialRingsLtPred92 : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → Birational m₀ → WittSubspaceNs138 fun n => n * m₀ n

end Arithmetic2.ProjectiveHeights
