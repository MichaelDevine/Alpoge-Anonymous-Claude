module
public import Proofs.NumberField.NumberFieldMvpolyPoly77

@[expose] public section

namespace aux_sym_5167.AuxNs6011

namespace AuxNs5443

theorem aux_le_lem_6782 (m : ℕ) : (1 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 m : ℝ) := by
  have h : 0 < aux_sym_4157.aux_sym_9553 m := by
    unfold aux_sym_4157.aux_sym_9553
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem exp_le_lem_142 {E c H R : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ c) (hH : 0 < H) (hR : 1 ≤ R)
    (h_step_39849 : c ≤ Real.log H → E * Real.log H ≤ Real.log R) :
    Real.exp (-(E * c)) * H ^ E ≤ R := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  by_cases h_step_39626 : c ≤ Real.log H
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp (Real.log R) := by
          apply Real.exp_le_exp.mpr
          have := h_step_39849 h_step_39626
          nlinarith [mul_nonneg hE hc]
      _ = R := Real.exp_log (by linarith)
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_step_39626)) hE]
      _ = 1 := Real.exp_zero
      _ ≤ R := hR

end AuxNs5443

open AuxNs5443 in
theorem aux_lem_27970 : AuxNs5443 := by
  intro n δ A hn hδ hA h_step_39849 g aux_sym_8921 hsep B hB a b hab aux_sym_8036
  have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| := lt_of_lt_of_le one_pos (hb1.trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left 1 _)).trans (hB 0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ (n : ℝ) - 1 - δ := by linarith
  have hc : 0 ≤ A * (1 + B) := mul_nonneg hA (by linarith)
  have key := exp_le_lem_142 hE hc hH (aux_le_lem_6782 _)
    (h_step_39849 g aux_sym_8921 hsep B hB a b hab aux_sym_8036)
  simpa only [mul_assoc] using key

end aux_sym_5167.AuxNs6011
