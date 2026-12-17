module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

namespace AuxNs6061

lemma aux_ne_lem_90 {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    ((1 / 2 + v / p : ℚ)).den ≠ 1 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have e := Rat.coe_int_num_of_den_eq_one h
  set n := (1 / 2 + v / p : ℚ).num
  have e2 : (2 * p * n : ℚ) = p + 2 * v := by
    rw [e]; field_simp
  have aux_sym_7858 : (2 * p * n : ℤ) = p + 2 * v := by exact_mod_cast e2
  have aux_sym_755 : 2 * ((p : ℤ) * n) = p + 2 * v := by rw [← aux_sym_7858]; ring
  generalize (p : ℤ) * n = k at aux_sym_755
  omega

end AuxNs6061

open AuxNs6061 in
theorem aux_lem_24370 : AuxNs6061 := by
  intro p hprime Λ a hp3
  have hp : p % 2 = 1 := by
    rcases hprime.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  constructor
  · intro hmem
    have e : aux_sym_8280 Λ ![1, 0] a =
        (((1 / 2 + (a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + (((a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [aux_sym_8280, aux_sym_728]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact aux_ne_lem_90 hp _ hmem.1
  · intro hmem
    have e : aux_sym_8280 Λ ![0, 1] a =
        ((((a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + ((1 / 2 + (a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [aux_sym_8280, aux_sym_728]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact aux_ne_lem_90 hp _ hmem.2

end AuxNs3019.AuxNs6114.AuxNs3397
