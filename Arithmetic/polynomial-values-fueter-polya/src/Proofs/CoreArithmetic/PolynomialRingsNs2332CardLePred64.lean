module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CardAbsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open Arithmetic2.TorusFourierNs28.Pair

def IsCardLePred64 (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, coreArithmeticDef_812 x = m ∧ coreArithmeticDef_150 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def coreArithmeticDef_2884 (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * coreArithmeticDef_444 (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def IsCardAbsLePred16 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, coreArithmeticDef_812 x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def IsCoreArithmeticEqPred866 : Prop := CombinatoricsGraphNs954 → CombinatoricsGraphNs918 → ∀ m₀, IsCardLePred64 m₀ → IsCardAbsLePred24 (coreArithmeticDef_2884 m₀)

def IsCoreArithmeticEqPred1570 : Prop := ∀ m₀, IsCardAbsLePred24 (coreArithmeticDef_2884 m₀) → IsCardAbsLePred16 fun n => ⌈coreArithmeticDef_2884 m₀ (1 / (n + 1))⌉₊

theorem core_arithmetic_eq_lem_6328 (divisors : CombinatoricsGraphNs954) (convexMeasureDef_460 : CombinatoricsGraphNs918) (m₀ : ℝ → ℕ) (small : IsCardLePred64 m₀)
    (polynomial_rings_eq_lem_6386 : IsCoreArithmeticEqPred866) (matrix_linear_exists_lem_586 : IsCoreArithmeticEqPred1570) : IsCardAbsLePred16 fun n => ⌈coreArithmeticDef_2884 m₀ (1 / (n + 1))⌉₊ :=
  matrix_linear_exists_lem_586 m₀ (polynomial_rings_eq_lem_6386 divisors convexMeasureDef_460 m₀ small)

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
