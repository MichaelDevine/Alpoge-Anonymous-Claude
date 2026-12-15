module
public import Proofs.CoreArithmetic.CorollariesProd106

@[expose] public section

namespace Corollaries

private theorem abs_le_lem_2098 {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, d ^ k * Nat.factorial k ≤ prodDef_106 n d (k + 1)
  | 0 => by simp [prodDef_106]; omega
  | k + 1 => by
    have ih := abs_le_lem_2098 d hn k
    have core_arithmetic_exists_lem_630 : (k + 1) * d ≤ n + (k + 1) * d := Nat.le_add_left _ _
    calc d ^ (k + 1) * Nat.factorial (k + 1) = (d ^ k * Nat.factorial k) * ((k + 1) * d) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ prodDef_106 n d (k + 1) * (n + (k + 1) * d) := Nat.mul_le_mul ih core_arithmetic_exists_lem_630
      _ = prodDef_106 n d (k + 1 + 1) := by
          rw [prodDef_106, prodDef_106, Finset.prod_range_succ _ (k + 1)]

private theorem prod_mem_lem_300 (k : ℕ) :
    Nat.factorial k * Nat.centralBinom k = ∏ i ∈ Finset.range k, (k + 1 + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  have h1 : Nat.factorial k * (k + 1).ascFactorial k = Nat.factorial (2 * k) := by
    rw [Nat.factorial_mul_ascFactorial, two_mul]
  have h2 : Nat.centralBinom k * Nat.factorial k * Nat.factorial k = Nat.factorial (2 * k) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rwa [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← h2]
  ring

theorem combinatorics_graph_le_lem_1642 {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    d ^ (k - 1) * Nat.factorial (k - 1) ≤ prodDef_106 n d k := by
  cases k with
  | zero => simp [prodDef_106]
  | succ k => simpa using abs_le_lem_2098 d hn k

theorem combinatorics_graph_le_lem_1688 {n k : ℕ} (matrix_linear_eq_lem_14132 : k < n) :
    Nat.factorial k * Nat.centralBinom k ≤ prodDef_106 n 1 k := by
  rw [prod_mem_lem_300, prodDef_106]
  exact Finset.prod_le_prod fun i _ => by omega

end Corollaries
