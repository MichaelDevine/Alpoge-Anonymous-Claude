module
public import Proofs.Galois.GaloisIntermediateFieldNumberField7

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

theorem aux_lem_19044 : numberFieldFinrankLogDef_34 := by
  intro F L _ _ _ _ _
  have h_step_7012 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_step_23571 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_step_48615 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_step_36814 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_step_7012]
    push_cast
    ring
  have h_step_19180 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_step_36814, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_step_33088 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have h_step_17363 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_step_23571
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [h_step_19180, h_step_48615]
  push_cast
  rw [div_le_div_iff₀ h_step_17363 (mul_pos h_step_17363 hn')]
  nlinarith [mul_nonneg h_step_33088 h_step_17363.le]

end aux_sym_5167.aux_sym_6953
