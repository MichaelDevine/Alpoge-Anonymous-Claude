module

public import Proofs.General.LogNnrealDefs3

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21

open aux_sym_9833

theorem aux_lem_30996 {ce c c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : AuxNs4777.LogStruct9 ce c' B x sc h) : AuxNs4777.LogStruct9 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.aux_sym_10381
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.aux_sym_5686, hs.aux_sym_9024, hs.fld_2017, (pow_le_pow_right₀ hT hc).trans hs.fld_2143,
    (pow_le_pow_right₀ h_step_36435 hc).trans hs.aux_sym_4805, (pow_le_pow_right₀ h_step_36435 hc).trans hs.fld_1990, hs.fld_1650, ?_, hs.aux_sym_3345,
    hs.log_fld_51, (pow_le_pow_right₀ h_step_36435 hc).trans hs.fld_2759, (pow_le_pow_right₀ hG hc).trans hs.fld_1383, hs.aux_sym_3761, hs.fld_2550⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end aux_sym_10207.AuxNs200.AuxStruct21
