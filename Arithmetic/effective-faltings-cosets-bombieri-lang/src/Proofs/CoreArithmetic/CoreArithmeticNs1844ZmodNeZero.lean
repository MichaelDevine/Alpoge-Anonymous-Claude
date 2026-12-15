module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs3014

private lemma zmod_ne_zero_of_prime_lem_28 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end CoreArithmeticNs3014

open CoreArithmeticNs3014 in
theorem core_arithmetic_eq_lem_4206 : CoreArithmeticNs3014 := by
  intro h_integral_hyp_50 h_le_hyp_4856 p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, val_fld_1424⟩ := h_integral_hyp_50 p hp h2
  have h_ne_zero_hyp_740 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_of_prime_lem_28 hp Nat.prime_two h2
  have h_zmod_ne_zero_hyp_2 : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_of_prime_lem_28 hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h_step_hyp_26934 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h_zmod_ne_zero_hyp_2 with hu | hu
  · have absDef_164 : p % 5 = 1 ∨ p % 5 = 4 := (h_le_hyp_4856 p hp h2 h5).mp hu
    have hidx : coreArithmeticDef_1434 p = p - 1 := by simp [coreArithmeticDef_1434, absDef_164]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF val_fld_1424
    have h_eq_hyp_2802 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [val_fld_1424]; ring
      exact mul_left_cancel₀ h_ne_zero_hyp_740 h
    rw [h_step_hyp_26934, Nat.cast_add, hF] at h_eq_hyp_2802
    simpa using h_eq_hyp_2802
  · have coeff_ne_zero_of_val_lem : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply h_ne_zero_hyp_740
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have absDef_164 : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => coeff_ne_zero_of_val_lem ((h_le_hyp_4856 p hp h2 h5).mpr h)
    have hidx : coreArithmeticDef_1434 p = p + 1 := by simp [coreArithmeticDef_1434, absDef_164]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at val_fld_1424
    exact (mul_eq_zero.mp val_fld_1424).resolve_left h_ne_zero_hyp_740

end Arithmetic2.CoreArithmeticNs1844
