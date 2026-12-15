module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

private theorem core_arithmetic_eq_lem_16460 (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem core_arithmetic_eq_lem_14252 : IsPolynomialRingsEqPred1368 := fun n => by
  linear_combination 4 * core_arithmetic_eq_lem_16460 n

end Corollaries
