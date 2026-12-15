module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs3274

theorem core_arithmetic_dvd_of_prime_lem_10 {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end CoreArithmeticNs3274

open CoreArithmeticNs3274 in
theorem core_arithmetic_eq_lem_22056 : CoreArithmeticNs3274 := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with core_arithmetic_eq_lem_15176
  set g := Finset.univ.gcd v with hg
  have sum_le_lem_332 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have h_dvd_hyp_164 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => h_dvd_hyp_164.trans (hdvd i)
    exact hcop p (core_arithmetic_dvd_of_prime_lem_10 hp (Or.inl rfl) (key 0)) (core_arithmetic_dvd_of_prime_lem_10 hp (Or.inl rfl) (key 1))
      (core_arithmetic_dvd_of_prime_lem_10 hp (Or.inr rfl) (key 2)) (core_arithmetic_dvd_of_prime_lem_10 hp (Or.inr rfl) (key 3))
  omega

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
