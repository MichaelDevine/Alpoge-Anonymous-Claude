module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

private theorem aux_eq_lem_10620 (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem aux_lem_18468 : auxDef_11534 := fun n => by
  linear_combination 4 * aux_eq_lem_10620 n

end AuxNs3019
