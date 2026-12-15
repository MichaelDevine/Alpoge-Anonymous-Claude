module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

namespace CoreArithmeticNs3536

lemma core_arithmetic_ne_lem_100 {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    ((1 / 2 + v / p : ℚ)).den ≠ 1 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have e := Rat.coe_int_num_of_den_eq_one h
  set n := (1 / 2 + v / p : ℚ).num
  have e2 : (2 * p * n : ℚ) = p + 2 * v := by
    rw [e]; field_simp
  have matrix_linear_eq_lem_9940 : (2 * p * n : ℤ) = p + 2 * v := by exact_mod_cast e2
  have matrix_linear_eq_lem_662 : 2 * ((p : ℤ) * n) = p + 2 * v := by rw [← matrix_linear_eq_lem_9940]; ring
  generalize (p : ℤ) * n = k at matrix_linear_eq_lem_662
  omega

end CoreArithmeticNs3536

open CoreArithmeticNs3536 in
theorem core_arithmetic_eq_lem_18772 : CoreArithmeticNs3536 := by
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
    have e : matrixZmodZmodDef_12 Λ ![1, 0] a =
        (((1 / 2 + (a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + (((a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [matrixZmodZmodDef_12, polynomialRingsDef_88]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact core_arithmetic_ne_lem_100 hp _ hmem.1
  · intro hmem
    have e : matrixZmodZmodDef_12 Λ ![0, 1] a =
        ((((a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + ((1 / 2 + (a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [matrixZmodZmodDef_12, polynomialRingsDef_88]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact core_arithmetic_ne_lem_100 hp _ hmem.2

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
