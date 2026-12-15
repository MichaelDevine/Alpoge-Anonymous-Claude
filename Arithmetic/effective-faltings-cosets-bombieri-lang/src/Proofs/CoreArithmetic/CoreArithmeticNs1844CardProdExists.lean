module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsCardProdExistsPred14 : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def IsCoreArithmeticEqPred2686 : Prop := IsPolyNatDegAbsLePred → IsCardProdExistsPred14

end Arithmetic2.CoreArithmeticNs1844
