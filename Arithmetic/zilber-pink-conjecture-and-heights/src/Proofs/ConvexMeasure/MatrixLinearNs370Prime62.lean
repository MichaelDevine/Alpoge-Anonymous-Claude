module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart51
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

open Classical in
def primeDef_62 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop,
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ConvexMeasureNs280 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').IsCardZmodLePred ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → ConvexMeasureNs40 J z L →
        ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ), A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * absDef_16 ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (schemes_curves_prop_lem_1272.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
            ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I →
            convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

end PlacedTensorLiouville.MatrixLinearNs370
