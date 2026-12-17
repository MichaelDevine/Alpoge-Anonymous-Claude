module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs5576

theorem of_prime_lem_34 {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end AuxNs5576

open AuxNs5576 in
theorem aux_lem_28501 : AuxNs5576 := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with aux_sym_6589
  set g := Finset.univ.gcd v with hg
  have aux_sym_2555 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have h_step_38245 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => h_step_38245.trans (hdvd i)
    exact hcop p (of_prime_lem_34 hp (Or.inl rfl) (key 0)) (of_prime_lem_34 hp (Or.inl rfl) (key 1))
      (of_prime_lem_34 hp (Or.inr rfl) (key 2)) (of_prime_lem_34 hp (Or.inr rfl) (key 3))
  omega

end aux_sym_5167.AuxNs3164.AuxNs3439
