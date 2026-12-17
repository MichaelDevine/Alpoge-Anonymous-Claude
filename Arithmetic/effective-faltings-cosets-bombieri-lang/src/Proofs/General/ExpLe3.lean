module
public import Proofs.General.Log15

@[expose] public section

namespace aux_sym_5167.AuxNs3164

private lemma exp_le_lem_293 (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp n * n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ n.cast_nonneg n)

theorem aux_lem_22846 : logDef_68 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (pow_pos hpos n) (exp_le_lem_293 n)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h
  linarith

end aux_sym_5167.AuxNs3164
