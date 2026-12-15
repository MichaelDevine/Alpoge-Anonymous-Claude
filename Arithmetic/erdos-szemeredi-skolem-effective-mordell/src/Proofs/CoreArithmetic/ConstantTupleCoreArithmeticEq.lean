import Proofs.PolynomialRings.ConstantTupleArtinGaloisNs674

namespace Arithmetic2.ConstantTuple

theorem core_arithmetic_eq_zero_lem_92 (M : ℕ) : absDef_420 0 M = 0 := rfl

theorem abs_le_lem_1094 (l M : ℕ) : absDef_420 (l + 1) M = 2 * M + absDef_420 l (8 * (2 * M + 1) ^ 2) := rfl

theorem core_arithmetic_le_of_abs_lem_26 : ∀ (l M M' : ℕ), M ≤ M' → absDef_420 l M ≤ absDef_420 l M'
  | 0, M, M', _ => by simp [core_arithmetic_eq_zero_lem_92]
  | l + 1, M, M', h => by
    rw [abs_le_lem_1094, abs_le_lem_1094]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := core_arithmetic_le_of_abs_lem_26 l _ _ h1
    omega

theorem core_arithmetic_le_lem_2522 (l M : ℕ) : absDef_420 l M ≤ absDef_420 (l + 1) M := by
  rw [abs_le_lem_1094]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := core_arithmetic_le_of_abs_lem_26 l _ _ h1
  omega

theorem abs_le_lem_862 (M l l' : ℕ) (h : l ≤ l') : absDef_420 l M ≤ absDef_420 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (core_arithmetic_le_lem_2522 _ M)

theorem abs_le_lem_2012 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := abs_le_lem_2012 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem abs_le_lem_1088 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem abs_le_lem_1714 : ∀ (l M : ℕ), absDef_420 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [core_arithmetic_eq_zero_lem_92]
  | l + 1, M => by
    rw [abs_le_lem_1094]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := abs_le_lem_1714 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      abs_le_lem_2012 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact abs_le_lem_1088 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem core_arithmetic_eq_lem_7086 : MatrixZmodStruct := by
  refine ⟨fun l l' M M' hl hM => ?_, abs_le_lem_1714⟩
  exact le_trans (core_arithmetic_le_of_abs_lem_26 l M M' hM) (abs_le_lem_862 M' l l' hl)

end Arithmetic2.ConstantTuple
