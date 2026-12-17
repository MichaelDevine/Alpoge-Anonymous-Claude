import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly114

namespace aux_sym_5167.AuxNs4873

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def derivationMatrixDetDef_24 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def auxDef_4352 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ derivationMatrixDetDef_24 D m g ∧ ∀ i, derivationMatrixDetDef_24 D m (g * z i)

def AuxNs164 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    auxDef_4352 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', derivationMatrixDetDef_24 D (m₀ n) g ∧ derivationMatrixDetDef_24 D (m₀ n) g' ∧ a = g / g'} = ⊤

def auxDef_7329 : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → AuxNs164 m₀ → AuxNs896 fun n => n * m₀ n

end aux_sym_5167.AuxNs4873
