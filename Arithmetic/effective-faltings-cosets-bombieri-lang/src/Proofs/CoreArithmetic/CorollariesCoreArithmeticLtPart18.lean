module
public import Proofs.AbelianHeights.CorollariesWittSubspaceNs508

@[expose] public section

namespace Corollaries

def IsCoreArithmeticLtPred86 (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def IsCoreArithmeticIffPred28 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsCoreArithmeticLtPred86 M x u ∧ u 0 = y

def IsCoreArithmeticEqPred1972 : Prop := IsTensorLiouvilleExistsPred24 → IsCoreArithmeticIffPred28

def IsCoreArithmeticIffPred20 : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, IsCoreArithmeticLtPred86 M (x + y) u ∧
    IsCoreArithmeticLtPred86 M x v ∧ IsCoreArithmeticLtPred86 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def IsCoreArithmeticEqPred2744 : Prop := IsTensorLiouvilleExistsPred24 → IsCoreArithmeticIffPred20

def IsCoreArithmeticEqPred534 : Prop := IsCoreArithmeticIffPred28 → IsCoreArithmeticIffPred20

end Corollaries
