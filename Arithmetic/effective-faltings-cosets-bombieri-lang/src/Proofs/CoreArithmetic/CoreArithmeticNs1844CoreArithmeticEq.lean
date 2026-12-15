module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs3644

private instance h_step_hyp_24204 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem core_arithmetic_eq_lem_1090 (p : ℕ) (hp : p % 5 ≠ 0) :
    legendreSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [legendreSym.mod]
  have hcast : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [hcast]
  generalize p % 5 = r at hp hlt ⊢
  interval_cases r <;> first | exact absurd rfl hp | decide

end CoreArithmeticNs3644

public theorem core_arithmetic_eq_lem_23706 : CoreArithmeticNs3644 := by
  intro p hp hp2 prop_fld_1748
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have deriv_coeff_nat_deg_le_lem_6 : ((legendreSym p 5 : ℤ) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p 5
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have absDef_164 : p % 5 ≠ 0 := by
    intro h
    exact prop_fld_1748 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  rw [← deriv_coeff_nat_deg_le_lem_6, hrec, CoreArithmeticNs3644.core_arithmetic_eq_lem_1090 p absDef_164]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    push_cast
    exact ZMod.neg_one_ne_one

end Arithmetic2.CoreArithmeticNs1844
