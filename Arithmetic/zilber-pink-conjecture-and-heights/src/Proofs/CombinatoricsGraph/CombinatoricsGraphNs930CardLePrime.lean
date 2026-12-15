import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G.CombinatoricsGraphNs930

open Finset

theorem card_le_of_prime_lem_28 {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

theorem combinatorics_graph_le_lem_1636 (k : ℕ) : (k + 1) ^ 3 ≤ 8 ^ k := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  calc (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = 8 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem prime_coprime_card_le_lem : ∀ n : ℕ, Nat.Coprime n 210 → n.divisors.card ^ 3 ≤ n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hc
    have hc' : Nat.Coprime p 210 := (Nat.coprime_pow_left_iff hk p 210).1 hc
    have h_le_hyp_6836 : 8 ≤ p := by
      by_contra h
      push Not at h
      interval_cases p <;> simp_all (config := {decide := true})
    rw [card_le_of_prime_lem_28 hp k]
    calc (k + 1) ^ 3 ≤ 8 ^ k := combinatorics_graph_le_lem_1636 k
      _ ≤ p ^ k := Nat.pow_le_pow_left h_le_hyp_6836 k
  | zero => intro h; norm_num at h
  | one => intro _; simp
  | coprime a b _ _ hab iha ihb =>
    intro hc
    rw [Nat.coprime_mul_iff_left] at hc
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hc.1) (ihb hc.2)

theorem abs_le_lem_870 (a : ℕ) : (a + 1) ^ 3 ≤ 8 * 2 ^ a := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a <;> norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]
      calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
        _ ≤ 2 * (k + 1) ^ 3 := this
        _ ≤ 2 * (8 * 2 ^ k) := by omega
        _ = 8 * 2 ^ (k + 1) := by ring

theorem abs_le_lem_2420 (a : ℕ) : (a + 1) ^ 3 ≤ 3 * 3 ^ a := by
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a <;> norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (k + 2) ^ 3 ≤ 3 * (k + 1) ^ 3 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]
      calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
        _ ≤ 3 * (k + 1) ^ 3 := this
        _ ≤ 3 * (3 * 3 ^ k) := by omega
        _ = 3 * 3 ^ (k + 1) := by ring

theorem abs_le_lem_586 (a : ℕ) : 5 * (a + 1) ^ 3 ≤ 8 * 5 ^ a := by
  rcases Nat.lt_or_ge a 1 with h | h
  · interval_cases a; norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (k + 2) ^ 3 ≤ 5 * (k + 1) ^ 3 := by
        ring_nf; nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
      calc 5 * (k + 1 + 1) ^ 3 = 5 * (k + 2) ^ 3 := by ring
        _ ≤ 5 * (5 * (k + 1) ^ 3) := by omega
        _ ≤ 5 * (8 * 5 ^ k) := by omega
        _ = 8 * 5 ^ (k + 1) := by ring

theorem abs_le_lem_1006 (a : ℕ) : 7 * (a + 1) ^ 3 ≤ 8 * 7 ^ a := by
  rcases Nat.lt_or_ge a 1 with h | h
  · interval_cases a; norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (k + 2) ^ 3 ≤ 7 * (k + 1) ^ 3 := by
        ring_nf; nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
      calc 7 * (k + 1 + 1) ^ 3 = 7 * (k + 2) ^ 3 := by ring
        _ ≤ 7 * (7 * (k + 1) ^ 3) := by omega
        _ ≤ 7 * (8 * 7 ^ k) := by omega
        _ = 8 * 7 ^ (k + 1) := by ring

theorem prime_coprime_card_le_lem_2 {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (e : ℕ) : Nat.Coprime (p ^ e) m :=
  Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 h)

theorem card_abs_ne_zero_lem (n : ℕ) : n.divisors.card ^ 3 ≤ 64 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have core_arithmetic_le_lem_1142 : n ≠ 0 := hn.ne'
  obtain ⟨a, n1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd core_arithmetic_le_lem_1142 2 (by norm_num)
  have hn1 : n1 ≠ 0 := by rintro rfl; simp at core_arithmetic_le_lem_1142
  obtain ⟨b, polynomial_rings_not_lem_24, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn1 3 (by norm_num)
  have hn2 : polynomial_rings_not_lem_24 ≠ 0 := by rintro rfl; simp at hn1
  obtain ⟨c, convexMeasureDef_106, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn2 5 (by norm_num)
  have hn3 : convexMeasureDef_106 ≠ 0 := by rintro rfl; simp at hn2
  obtain ⟨e, m, h7, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn3 7 (by norm_num)
  have matrix_linear_eq_zero_lem_508 : ¬ 2 ∣ m := fun h => h2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _)
  have prop_fld_212 : ¬ 3 ∣ m := fun h => h3 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
  have h_dvd_hyp_100 : ¬ 5 ∣ m := fun h => h5 (Dvd.dvd.mul_left h _)
  have matrix_eq_lem_588 : Nat.Coprime m 210 := by
    have h_eq_hyp_164 : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
    rw [h_eq_hyp_164]
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 matrix_linear_eq_zero_lem_508).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 prop_fld_212).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h_dvd_hyp_100).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7).symm
  rw [Nat.Coprime.card_divisors_mul (prime_coprime_card_le_lem_2 Nat.prime_two h2 a),
    Nat.Coprime.card_divisors_mul (prime_coprime_card_le_lem_2 Nat.prime_three h3 b),
    Nat.Coprime.card_divisors_mul (prime_coprime_card_le_lem_2 (by norm_num) h5 c),
    Nat.Coprime.card_divisors_mul (prime_coprime_card_le_lem_2 (by norm_num) h7 e),
    card_le_of_prime_lem_28 Nat.prime_two, card_le_of_prime_lem_28 Nat.prime_three, card_le_of_prime_lem_28 (by norm_num),
    card_le_of_prime_lem_28 (by norm_num)]
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  have hA := abs_le_lem_870 a
  have hB := abs_le_lem_2420 b
  have hC := abs_le_lem_586 c
  have hE := abs_le_lem_1006 e
  have hT := prime_coprime_card_le_lem m matrix_eq_lem_588
  generalize (a + 1) ^ 3 = A at hA ⊢
  generalize (b + 1) ^ 3 = B at hB ⊢
  generalize (c + 1) ^ 3 = C at hC ⊢
  generalize (e + 1) ^ 3 = E at hE ⊢
  generalize m.divisors.card ^ 3 = T at hT ⊢
  generalize 2 ^ a = P at hA ⊢
  generalize 3 ^ b = Q at hB ⊢
  generalize 5 ^ c = R at hC ⊢
  generalize 7 ^ e = S at hE ⊢
  have key := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC) hE) hT
  have linear_recurrence_eq_lem_500 : 35 * (A * (B * (C * (E * T)))) ≤ 1536 * (P * (Q * (R * (S * m)))) := by
    calc 35 * (A * (B * (C * (E * T)))) = A * B * (5 * C) * (7 * E) * T := by ring
      _ ≤ 8 * P * (3 * Q) * (8 * R) * (8 * S) * m := key
      _ = 1536 * (P * (Q * (R * (S * m)))) := by ring
  generalize A * (B * (C * (E * T))) = X at linear_recurrence_eq_lem_500 ⊢
  generalize P * (Q * (R * (S * m))) = Y at linear_recurrence_eq_lem_500 ⊢
  omega

end AbelianHeightsNs446.G.CombinatoricsGraphNs930

namespace AbelianHeightsNs446.G

theorem combinatorics_graph_eq_lem_148 : AbelianHeightsNs446.G.MatrixLinearNs2260 := AbelianHeightsNs446.G.CombinatoricsGraphNs930.card_abs_ne_zero_lem

end AbelianHeightsNs446.G
