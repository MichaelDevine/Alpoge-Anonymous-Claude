import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart31

open UniqueFactorizationMonoid

theorem coprime_le_lem_16 :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  PlacedTensorLiouville.core_arithmetic_eq_lem_22806
