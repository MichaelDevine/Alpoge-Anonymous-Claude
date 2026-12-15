module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart18

@[expose] public section

namespace Corollaries

def CoreArithmeticFieldNs10 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def IsCoreArithmeticIffPred26 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsCoreArithmeticLtPred86 M x u ∧ u 0 = y

def IsCoreArithmeticIffPred44 (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, IsCoreArithmeticLtPred86 M (x + y) u ∧
    IsCoreArithmeticLtPred86 M x v ∧ IsCoreArithmeticLtPred86 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def IsCoreArithmeticEqPred1720 : Prop :=
  ∀ M₁ : ℕ, CoreArithmeticFieldNs10 M₁ → IsCoreArithmeticIffPred26 (max M₁ 2)

def IsCoreArithmeticEqPred38 : Prop :=
  ∀ M₁ : ℕ, CoreArithmeticFieldNs10 M₁ → IsCoreArithmeticIffPred44 (max M₁ 2)

def IsCoreArithmeticEqPred182 : Prop :=
  ∀ M₀ : ℕ, IsCoreArithmeticIffPred26 M₀ → IsCoreArithmeticIffPred44 M₀

end Corollaries
