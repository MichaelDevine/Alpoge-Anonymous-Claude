module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement

def IsProdLePred26 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
