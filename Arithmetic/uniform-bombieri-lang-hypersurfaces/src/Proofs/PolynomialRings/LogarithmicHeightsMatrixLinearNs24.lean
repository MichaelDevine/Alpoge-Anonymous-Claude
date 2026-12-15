import Proofs.AbelianHeights.LogarithmicHeightsAbelianHeightsEq

namespace Arithmetic2.LogarithmicHeights

open IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K)
  (μ : ValuationSubring K → ℕ)

def MatrixLinearNs24 (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
  (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π → ∃ u : Fin n → O,
    O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m

def polynomial_rings_eq_lem_4130 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', MatrixLinearNs24 D μ m g ∧ MatrixLinearNs24 D μ m g' ∧ a = g / g'}
end

def ConvexMeasureNs564 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (⊤ : IntermediateField k K).FG →
  (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) → IsTranscendenceBasis k z →
  (Matrix.of fun i j => D i (z j)) = 1 → ∀ (μ : ValuationSubring K → ℕ) (T : Finset K),
    (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) → (∃ l, Algebra.IsAlgebraic (polynomial_rings_eq_lem_4130 D μ l) K) → polynomial_rings_eq_lem_4130 D μ (m₀ n) = ⊤

def IsPolynomialRingsLtPred92 : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → ConvexMeasureNs564 m₀ → WittSubspaceNs138 fun n => n * m₀ n

end Arithmetic2.LogarithmicHeights
