module
public import Proofs.ZMod.ZmodPrimeLog4

@[expose] public section

namespace aux_sym_5167.AuxNs3164

private theorem lt_of_prime_lem_16 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    0 < auxDef_6870 p ∧ ¬ p ∣ auxDef_6870 p := by
  have h3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · have := hp.two_le
      rcases h with ⟨m, rfl⟩
      omega
  unfold auxDef_6870
  split_ifs
  · refine ⟨by omega, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨by omega, fun h => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem aux_lem_5685 : auxDef_11569 := by
  intro hdvd hlift p n h2 h5 ⟨hp, hpn, hsq, hprim⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hsq
    · exact h
  obtain ⟨h_step_14311, hpI⟩ := lt_of_prime_lem_16 hp h2
  have hpg : p ∣ Nat.fib (Nat.gcd n (auxDef_6870 p)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpn (hdvd p hp h2 h5)
  have hg : Nat.gcd n (auxDef_6870 p) = n := by
    have hle := Nat.gcd_le_left (auxDef_6870 p) hn
    have hpos := Nat.gcd_pos_of_pos_right n h_step_14311
    by_contra aux_sym_8036
    exact hprim _ hpos (lt_of_le_of_ne hle aux_sym_8036) hpg
  obtain ⟨k, hk⟩ : n ∣ auxDef_6870 p := Nat.gcd_eq_left_iff_dvd.mp hg
  have hpk : ¬ p ∣ k := fun h => hpI (hk ▸ dvd_mul_of_dvd_right h n)
  rw [hk]
  exact hlift p n k hp hpn hsq hpk

end aux_sym_5167.AuxNs3164
