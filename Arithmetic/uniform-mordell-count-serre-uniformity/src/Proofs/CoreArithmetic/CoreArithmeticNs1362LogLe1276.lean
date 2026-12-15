module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

open Real

namespace CoreArithmeticNs3358

theorem log_le_lem_1276 (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ tensorLiouvilleDef_6 d h p := by
  unfold tensorLiouvilleDef_6
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end CoreArithmeticNs3358

theorem core_arithmetic_eq_lem_5116 : CoreArithmeticNs3358 := by
  intro p d h _ hh hlt
  have h_dvd_hyp_98 := CoreArithmeticNs3358.log_le_lem_1276 d p (h := h) hh
  have h2 : (2 : ℝ) ≤ tensorLiouvilleDef_6 d h p := le_trans (by norm_num) h_dvd_hyp_98
  have deriv_coeff_nat_deg_le_lem_6 : tensorLiouvilleDef_6 d h p ≤ tensorLiouvilleDef_6 d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
