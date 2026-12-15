module
public import Proofs.ArtinGalois.PolynomialRingsNs1300ArtinGalois1076

@[expose] public section

namespace Corollaries.PolynomialRingsNs1300

theorem prime_eq_lem_136 : IsArtinGaloisNeZeroPred28 := by
  rintro c m - ⟨y, hy⟩ p hp matrix_linear_eq_lem_7668 hpc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow (n := 2) (by
    rw [sq, ← hy]
    exact dvd_mul_of_dvd_right matrix_linear_eq_lem_7668 c)
  have hcop : IsCoprime ((p : ℤ) ^ 2) c :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hpc).pow_left
  exact hcop.dvd_of_dvd_mul_right (by
    rw [mul_comm, hy, ← sq]
    exact pow_dvd_pow_of_dvd hpy 2)

end Corollaries.PolynomialRingsNs1300
