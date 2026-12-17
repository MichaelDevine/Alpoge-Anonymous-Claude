module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open Real

namespace AuxNs5720

theorem aux_le_lem_8287 (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ aux_sym_226 d h p := by
  unfold aux_sym_226
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end AuxNs5720

theorem aux_lem_6655 : AuxNs5720 := by
  intro p d h _ hh hlt
  have h_step_21241 := AuxNs5720.aux_le_lem_8287 d p (h := h) hh
  have h2 : (2 : ℝ) ≤ aux_sym_226 d h p := le_trans (by norm_num) h_step_21241
  have aux_sym_5406 : aux_sym_226 d h p ≤ aux_sym_226 d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end AuxNs3019.AuxNs6114.AuxNs2389
