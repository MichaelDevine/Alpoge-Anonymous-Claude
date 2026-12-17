module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly79

@[expose] public section

namespace AuxNs3019.AuxNs3808

theorem aux_lem_16712 : auxDef_8927 := by
  rintro c m - ⟨y, hy⟩ p hp aux_sym_6094 hpc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow (n := 2) (by
    rw [sq, ← hy]
    exact dvd_mul_of_dvd_right aux_sym_6094 c)
  have hcop : IsCoprime ((p : ℤ) ^ 2) c :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hpc).pow_left
  exact hcop.dvd_of_dvd_mul_right (by
    rw [mul_comm, hy, ← sq]
    exact pow_dvd_pow_of_dvd hpy 2)

end AuxNs3019.AuxNs3808
