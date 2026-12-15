module
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdealPart3

@[expose] public section

namespace Arithmetic2.AbelianHeights

open NumberField Module

theorem core_arithmetic_eq_lem_14738 : DiscrFinrankLogStruct12 := by
  intro F L _ _ _ _ _
  have h_finrank_hyp_4 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_eq_hyp_4166 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_finrank_hyp_62 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_abs_hyp_98 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_finrank_hyp_4]
    push_cast
    ring
  have h_log_abs_hyp_6 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_abs_hyp_98, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_log_le_hyp_632 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have h_finrank_lt_hyp_14 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_eq_hyp_4166
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [h_log_abs_hyp_6, h_finrank_hyp_62]
  push_cast
  rw [div_le_div_iff₀ h_finrank_lt_hyp_14 (mul_pos h_finrank_lt_hyp_14 hn')]
  nlinarith [mul_nonneg h_log_le_hyp_632 h_finrank_lt_hyp_14.le]

end Arithmetic2.AbelianHeights
