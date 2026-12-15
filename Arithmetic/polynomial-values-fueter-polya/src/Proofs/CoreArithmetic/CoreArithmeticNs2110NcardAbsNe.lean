module
public import Proofs.CoreArithmetic.TorusFourierNs28CoreArithmetic812

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

def IsNcardAbsNeZeroPred (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → coreArithmeticDef_150 e = 1 →
  coreArithmeticDef_812 e ≤ B → coreArithmeticDef_812 z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      coreArithmeticDef_812 (coreArithmeticDef_130 y) ≤ coreArithmeticDef_812 e ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (z - y)) ≤ coreArithmeticDef_812 e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def IsCoreArithmeticLePred404 (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  derivIntegralDef 4 n a ≤ K ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2

def IsCoreArithmeticEqZeroPred : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), coreArithmeticDef_812 x₁ = m → coreArithmeticDef_812 x₂ = m →
  coreArithmeticDef_812 x₃ = m → coreArithmeticDef_812 x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def CoreArithmeticNs3362 : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ coreArithmeticDef_150 x ∧ (∀ i, coreArithmeticDef_150 x ∣ x i) ∧ (x ≠ 0 → 0 < coreArithmeticDef_150 x ∧ coreArithmeticDef_150 (coreArithmeticDef_130 x) = 1) ∧
    x = coreArithmeticDef_150 x • coreArithmeticDef_130 x ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (-x)) = coreArithmeticDef_812 (coreArithmeticDef_130 x) ∧
    (x ⬝ᵥ y = 0 ↔ coreArithmeticDef_130 x ⬝ᵥ y = 0 ∨ x = 0) ∧ coreArithmeticDef_812 (coreArithmeticDef_130 x) ≤ coreArithmeticDef_812 x

def CoreArithmeticNs110 : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ coreArithmeticDef_496 d n, ∀ q ∈ coreArithmeticDef_496 d n, ({matrixLinearDef_666 : (Fin d → ℤ) × (Fin d → ℤ) |
    matrixLinearDef_666.1 ∈ coreArithmeticDef_496 d n ∧ matrixLinearDef_666.2 ∈ coreArithmeticDef_496 d n ∧ R p q matrixLinearDef_666.1 matrixLinearDef_666.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ coreArithmeticDef_496 d n, ∀ s ∈ coreArithmeticDef_496 d n, ({polynomialRingsDef_1072 : (Fin d → ℤ) × (Fin d → ℤ) |
    polynomialRingsDef_1072.1 ∈ coreArithmeticDef_496 d n ∧ polynomialRingsDef_1072.2 ∈ coreArithmeticDef_496 d n ∧ R polynomialRingsDef_1072.1 polynomialRingsDef_1072.2 r s}.ncard : ℝ) ≤ K) →
  coreArithmeticDef_2580 d n R a ≤ K * normSumDef_2 d n a ^ 2

def IsCoreArithmeticLePred70 : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → coreArithmeticDef_2580 d n R a ≤ coreArithmeticDef_2580 d n S a) ∧
  coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ coreArithmeticDef_2580 d n R a + coreArithmeticDef_2580 d n S a ∧
  coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = coreArithmeticDef_2580 d n R a

def CoreArithmeticNs126 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * normSumDef_2 d n a ^ 2

def IsConvexMeasureExistsPred : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ IsCoreArithmeticNeZeroPred10 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def CoreArithmeticNs1814 : Prop := ∀ C : ℝ → ℝ, IsNcardAbsNeZeroPred C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  coreArithmeticDef_2580 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2

def IsCoreArithmeticLePred322 : Prop := ∀ C : ℝ → ℝ, IsNcardAbsNeZeroPred C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  coreArithmeticDef_2580 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2

def IsCoreArithmeticLePred432 : Prop := ∀ C : ℝ → ℝ, IsNcardAbsNeZeroPred C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → coreArithmeticDef_2580 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
