module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

private theorem PadicPrimeNs.of_prime_lem_106 {R : Type*} [CommRing R] {q y c : R} (hq : Prime q)
    (hc : q ∣ c) (hyc : q ∣ y * (y + c)) : q ∣ y :=
  (hq.dvd_or_dvd hyc).elim id fun h => (dvd_add_left hc).1 h

theorem aux_lem_6299 : primeDef_18 := by
  intro p _ y c k hc hyc
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  induction k generalizing y c with
  | zero =>
    rw [zero_add, pow_one] at hc ⊢
    rw [mul_zero, zero_add, pow_one] at hyc
    exact PadicPrimeNs.of_prime_lem_106 hp hc hyc
  | succ k ih =>
    obtain ⟨c', rfl⟩ := (dvd_pow_self _ (by omega)).trans hc
    obtain ⟨y', rfl⟩ := PadicPrimeNs.of_prime_lem_106 hp (dvd_mul_right _ _)
      ((dvd_pow_self _ (by omega)).trans hyc)
    have hp0 : (p : ℤ_[p]) ≠ 0 := hp.ne_zero
    rw [pow_succ', mul_dvd_mul_iff_left hp0] at hc ⊢
    have h_step_41848 : (p : ℤ_[p]) ^ 2 * p ^ (2 * k + 1) ∣ p ^ 2 * (y' * (y' + c')) := by
      convert hyc using 1 <;> ring
    exact ih y' c' hc ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 h_step_41848)

end AuxNs3019
