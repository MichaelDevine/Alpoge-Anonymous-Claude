module
public import Proofs.WittSubspace.PairAbsNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open Arithmetic2.TorusFourierNs28.Pair

def IsCardAbsLePred24 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, coreArithmeticDef_812 x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def IsCardExistsPred78 : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, coreArithmeticDef_812 x = m ∧ coreArithmeticDef_150 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def CombinatoricsGraphNs918 : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ abs_exists_lem_108 : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, coreArithmeticDef_812 x = m → coreArithmeticDef_812 y = m → abs_exists_lem_108 x = abs_exists_lem_108 y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, coreArithmeticDef_812 x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image abs_exists_lem_108).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def IsCoreArithmeticExistsPred114 : Prop := CombinatoricsGraphNs954 → CombinatoricsGraphNs918 → IsCardExistsPred78 → ∃ C : ℝ → ℝ, IsCardAbsLePred24 C

theorem core_arithmetic_prop_lem_1920 (divisors : CombinatoricsGraphNs954) (convexMeasureDef_460 : CombinatoricsGraphNs918) (small : IsCardExistsPred78) (convexMeasureDef_660 : IsCoreArithmeticExistsPred114) :
    ∃ C : ℝ → ℝ, IsCardAbsLePred24 C :=
  convexMeasureDef_660 divisors convexMeasureDef_460 small

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
