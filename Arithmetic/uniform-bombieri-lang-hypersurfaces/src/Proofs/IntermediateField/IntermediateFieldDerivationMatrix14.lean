import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
namespace AuxNs2186.AuxNs6091
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def AuxNs60 (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def aux_sym_6290 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', AuxNs60 D μ m g ∧ AuxNs60 D μ m g' ∧ a = g / g'}
end
def AuxNs985 (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → aux_sym_9017.AuxNs360 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def AuxNs1888 : Prop := AuxNs985 fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (aux_sym_6290 D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), aux_sym_6290 D μ m = ⊤
def auxDef_5693 : Prop := AuxNs985 fun n k K _ _ _ D => auxDef_13048 k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', AuxNs315 D m g ∧ AuxNs315 D m g' ∧ a = g / g'} = ⊤
def auxDef_3283 : Prop := AuxNs985 fun n k K _ _ _ D => IsAlgClosed k → auxDef_13048 k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | AuxNs315 D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end AuxNs2186.AuxNs6091
