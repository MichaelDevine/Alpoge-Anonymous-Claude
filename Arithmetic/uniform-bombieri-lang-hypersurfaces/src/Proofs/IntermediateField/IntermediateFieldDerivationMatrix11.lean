import Proofs.NumberField.NumberFieldMvpolyFinrank93

namespace aux_sym_5167.AuxNs1180

open IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K)
  (μ : ValuationSubring K → ℕ)

def AuxNs60 (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
  (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π → ∃ u : Fin n → O,
    O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m

def aux_sym_6290 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', AuxNs60 D μ m g ∧ AuxNs60 D μ m g' ∧ a = g / g'}
end

def AuxNs1888 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (⊤ : IntermediateField k K).FG →
  (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) → IsTranscendenceBasis k z →
  (Matrix.of fun i j => D i (z j)) = 1 → ∀ (μ : ValuationSubring K → ℕ) (T : Finset K),
    (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) → (∃ l, Algebra.IsAlgebraic (aux_sym_6290 D μ l) K) → aux_sym_6290 D μ (m₀ n) = ⊤

def auxDef_7329 : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → AuxNs1888 m₀ → AuxNs896 fun n => n * m₀ n

end aux_sym_5167.AuxNs1180
