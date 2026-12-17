module
public import Proofs.Prime.CoprimeFinsetProd

@[expose] public section

namespace AuxNs3019

private theorem aux_le_lem_8987 {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, d ^ k * Nat.factorial k ≤ finsetProdDef_22 n d (k + 1)
  | 0 => by simp [finsetProdDef_22]; omega
  | k + 1 => by
    have ih := aux_le_lem_8987 d hn k
    have aux_sym_5024 : (k + 1) * d ≤ n + (k + 1) * d := Nat.le_add_left _ _
    calc d ^ (k + 1) * Nat.factorial (k + 1) = (d ^ k * Nat.factorial k) * ((k + 1) * d) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ finsetProdDef_22 n d (k + 1) * (n + (k + 1) * d) := Nat.mul_le_mul ih aux_sym_5024
      _ = finsetProdDef_22 n d (k + 1 + 1) := by
          rw [finsetProdDef_22, finsetProdDef_22, Finset.prod_range_succ _ (k + 1)]

private theorem finset_prod_eq_lem_18 (k : ℕ) :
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

theorem aux_le_lem_5580 {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    d ^ (k - 1) * Nat.factorial (k - 1) ≤ finsetProdDef_22 n d k := by
  cases k with
  | zero => simp [finsetProdDef_22]
  | succ k => simpa using aux_le_lem_8987 d hn k

theorem aux_le_lem_5681 {n k : ℕ} (aux_sym_11025 : k < n) :
    Nat.factorial k * Nat.centralBinom k ≤ finsetProdDef_22 n 1 k := by
  rw [finset_prod_eq_lem_18, finsetProdDef_22]
  exact Finset.prod_le_prod fun i _ => by omega

end AuxNs3019
