import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs2322

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs2042
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def MatrixLinearNs24 (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def polynomial_rings_eq_lem_4130 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', MatrixLinearNs24 D μ m g ∧ MatrixLinearNs24 D μ m g' ∧ a = g / g'}
end
def ConvexMeasureNs240 (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → UniformBounds.CoreArithmeticNs184 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def ConvexMeasureNs564 : Prop := ConvexMeasureNs240 fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (polynomial_rings_eq_lem_4130 D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), polynomial_rings_eq_lem_4130 D μ m = ⊤
def IsAbsExistsPred164 : Prop := ConvexMeasureNs240 fun n k K _ _ _ D => GeneralType k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
def IsArtinGaloisExistsPred110 : Prop := ConvexMeasureNs240 fun n k K _ _ _ D => IsAlgClosed k → GeneralType k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | Regular2 D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end UniformPoints2.PolynomialRingsNs2042
