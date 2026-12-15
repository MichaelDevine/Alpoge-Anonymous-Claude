import Proofs.PolynomialRings.RothPolynomialRings1134Part2

section

namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth

def coreArithmeticDef_2692 (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def coreArithmeticDef_2606 (n d t : ℕ) : ℕ := coreArithmeticDef_2692 (2 * (n - 1)) (polynomialRingsDef_1134 n d t) + polynomialRingsDef_482 n d t + 4 * n

def coreArithmeticDef_118 (n d t : ℕ) : ℕ := 6 * coreArithmeticDef_2606 n d t + polynomialRingsDef_1134 n d t + 8 * (d + 2)

def coreArithmeticDef_2180 (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  polynomialRingsDef_1066 (polynomialRingsDef_388 (B (coreArithmeticDef_118 n d t)) (B (coreArithmeticDef_118 n d t)) (coreArithmeticDef_118 n d t)) d

def IsCoreArithmeticExistsPred436 (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, IsPolynomialRingsLePred16 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      IsMvpolyPolyLogExistsPred12 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ExplicitBounds.RothTheorem
