module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

private theorem core_arithmetic_lt_of_prime_lem_8 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    0 < coreArithmeticDef_1434 p ∧ ¬ p ∣ coreArithmeticDef_1434 p := by
  have h3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · have := hp.two_le
      rcases h with ⟨m, rfl⟩
      omega
  unfold coreArithmeticDef_1434
  split_ifs
  · refine ⟨by omega, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨by omega, fun h => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem core_arithmetic_lt_lem_126 : IsCoreArithmeticNePred20 := by
  intro hdvd hlift p n h2 h5 ⟨hp, hpn, hsq, hprim⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hsq
    · exact h
  obtain ⟨h_ideal_norm_ideal_lt_hyp_4, hpI⟩ := core_arithmetic_lt_of_prime_lem_8 hp h2
  have hpg : p ∣ Nat.fib (Nat.gcd n (coreArithmeticDef_1434 p)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpn (hdvd p hp h2 h5)
  have hg : Nat.gcd n (coreArithmeticDef_1434 p) = n := by
    have hle := Nat.gcd_le_left (coreArithmeticDef_1434 p) hn
    have hpos := Nat.gcd_pos_of_pos_right n h_ideal_norm_ideal_lt_hyp_4
    by_contra coeff_ne_zero_of_val_lem
    exact hprim _ hpos (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem) hpg
  obtain ⟨k, hk⟩ : n ∣ coreArithmeticDef_1434 p := Nat.gcd_eq_left_iff_dvd.mp hg
  have hpk : ¬ p ∣ k := fun h => hpI (hk ▸ dvd_mul_of_dvd_right h n)
  rw [hk]
  exact hlift p n k hp hpn hsq hpk

end Arithmetic2.CoreArithmeticNs1844
