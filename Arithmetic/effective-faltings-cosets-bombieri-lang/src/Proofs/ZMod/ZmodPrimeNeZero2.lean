module
public import Proofs.ZMod.ZmodPrimeLog4
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs5139

private lemma zmod_ne_zero_of_prime_lem_13 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end AuxNs5139

open AuxNs5139 in
theorem aux_lem_5451 : AuxNs5139 := by
  intro h_step_54194 h_step_17517 p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, aux_sym_2568⟩ := h_step_54194 p hp h2
  have h_step_21213 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_of_prime_lem_13 hp Nat.prime_two h2
  have h_step_14804 : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_of_prime_lem_13 hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h_step_23817 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h_step_14804 with hu | hu
  · have aux_sym_3024 : p % 5 = 1 ∨ p % 5 = 4 := (h_step_17517 p hp h2 h5).mp hu
    have hidx : auxDef_6870 p = p - 1 := by simp [auxDef_6870, aux_sym_3024]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF aux_sym_2568
    have h_step_16127 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [aux_sym_2568]; ring
      exact mul_left_cancel₀ h_step_21213 h
    rw [h_step_23817, Nat.cast_add, hF] at h_step_16127
    simpa using h_step_16127
  · have aux_sym_8036 : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply h_step_21213
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have aux_sym_3024 : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => aux_sym_8036 ((h_step_17517 p hp h2 h5).mpr h)
    have hidx : auxDef_6870 p = p + 1 := by simp [auxDef_6870, aux_sym_3024]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at aux_sym_2568
    exact (mul_eq_zero.mp aux_sym_2568).resolve_left h_step_21213

end aux_sym_5167.AuxNs3164
