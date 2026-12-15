module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

private theorem core_arithmetic_dvd_lem_152 {p n k : ℕ} (hpn : p ∣ Nat.fib n)
    (hc : (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2])
    (core_arithmetic_eq_lem_1694 : p ^ 2 ∣ Nat.fib (n * k)) :
    p ^ 2 ∣ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) := by
  have d1 : (p : ℤ) ^ 2 ∣ (Nat.fib n : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2
  have d2 : (p : ℤ) ^ 2 ∣ (Nat.fib (n * k) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 core_arithmetic_eq_lem_1694
  have d3 := dvd_add (dvd_trans d1 hc.dvd) d2
  rw [sub_add_cancel] at d3
  exact_mod_cast d3

private theorem core_arithmetic_dvd_of_prime_lem {p n j : ℕ} (hp : p.Prime) (hpn : p ∣ Nat.fib n) :
    ¬ p ∣ Nat.fib (n + 1) ^ j := by
  intro h
  have h1 := hp.dvd_of_dvd_pow h
  have hg : p ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd hpn h1
  rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem core_arithmetic_le_lem_6624 : IsCoreArithmeticEqPred616 := by
  intro h p n k hp hpn h_step_hyp_900 hpk core_arithmetic_eq_lem_1694
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) hpk
    · exact hk
  have d := core_arithmetic_dvd_lem_152 hpn (h n k hk) core_arithmetic_eq_lem_1694
  obtain ⟨m, hm⟩ := hpn
  have matrix_linear_eq_lem_7668 : ¬ p ∣ m := by
    rintro ⟨l, rfl⟩
    exact h_step_hyp_900 ⟨l, by rw [hm]; ring⟩
  rw [hm, show k * (p * m) * Nat.fib (n + 1) ^ (k - 1) = p * (k * m * Nat.fib (n + 1) ^ (k - 1)) by
    ring, pow_two] at d
  have d' := (Nat.mul_dvd_mul_iff_left hp.pos).1 d
  rcases hp.dvd_mul.1 d' with h1 | h1
  · rcases hp.dvd_mul.1 h1 with h2 | h2
    · exact hpk h2
    · exact matrix_linear_eq_lem_7668 h2
  · exact core_arithmetic_dvd_of_prime_lem hp ⟨m, hm⟩ h1

end Arithmetic2.CoreArithmeticNs1844
