module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs2990

private lemma core_arithmetic_dvd_lem_122 (n k : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 ∣
        (Nat.fib ((n + 1) * (k + 1)) : ℤ) - (k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k ∧
      (Nat.fib (n + 1) : ℤ) ∣
        (Nat.fib ((n + 1) * (k + 1) + 1) : ℤ) - Nat.fib (n + 1 + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, core_arithmetic_eq_lem_15176⟩⟩ := ih
    have h1 : Nat.fib ((n + 1) * (k + 1 + 1)) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by
      rw [show (n + 1) * (k + 1 + 1) = (n + 1) * (k + 1) + n + 1 by ring]
      exact Nat.fib_add _ _
    have h2 : Nat.fib ((n + 1) * (k + 1 + 1) + 1) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by
      rw [show (n + 1) * (k + 1 + 1) + 1 = (n + 1) * (k + 1) + (n + 1) + 1 by ring]
      exact Nat.fib_add _ _
    have h3 : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have e1 : (Nat.fib ((n + 1) * (k + 1 + 1)) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by exact_mod_cast h1
    have e2 : (Nat.fib ((n + 1) * (k + 1 + 1) + 1) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by exact_mod_cast h2
    have matrix_linear_eq_lem_9940 : (Nat.fib (n + 1 + 1) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast h3
    push_cast at hu core_arithmetic_eq_lem_15176 ⊢
    constructor
    · refine ⟨u * Nat.fib n + v - (k + 1) * Nat.fib (n + 1 + 1) ^ k, ?_⟩
      linear_combination e1 + (Nat.fib n : ℤ) * hu + (Nat.fib (n + 1) : ℤ) * core_arithmetic_eq_lem_15176 -
        ((k : ℤ) + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k * matrix_linear_eq_lem_9940
    · refine ⟨(k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k + Nat.fib (n + 1) ^ 2 * u +
        v * Nat.fib (n + 1 + 1), ?_⟩
      linear_combination e2 + (Nat.fib (n + 1) : ℤ) * hu + (Nat.fib (n + 1 + 1) : ℤ) * core_arithmetic_eq_lem_15176

end CoreArithmeticNs2990

theorem core_arithmetic_exists_lem_682 : CoreArithmeticNs2990 := by
  intro n k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => simp
  | succ n =>
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    simpa using (CoreArithmeticNs2990.core_arithmetic_dvd_lem_122 n k).1

end Arithmetic2.CoreArithmeticNs1844
