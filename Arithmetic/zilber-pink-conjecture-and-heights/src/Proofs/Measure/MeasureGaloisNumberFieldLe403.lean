module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem aux_le_lem_2327 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ aux_sym_11017 p ∧ aux_sym_11017 p ≤ aux_sym_5427 ∧ 2 * aux_sym_11017 p ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p := by
  have h_step_4520 := K.aux_sym_7415
  have h_step_13241 : sc.T ^ c ≤ g.β := h_step_4520.1.2.2.2.1
  have h_step_30095 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ h_step_30095
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans h_step_13241
  have h_step_45884 : (1 : ℝ) ≤ g.β * aux_sym_5427 := one_le_mul_of_one_le_of_one_le hβ h_step_30095
  have h1 : g.β ≤ g.β * aux_sym_5427 := le_mul_of_one_le_right (by linarith) h_step_30095
  have h2 : g.β * aux_sym_5427 ≤ (g.β * aux_sym_5427) ^ 3 := le_self_pow₀ h_step_45884 (by norm_num)
  have hP2 : (2 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := finrank_ideal_le_lem_7 p
  have h_step_5156 : 1 ≤ ringHomDef_152 p := hf1
  have h_step_35511 : ringHomDef_152 p ≤ Fintype.card w.D := by rw [AuxNs1686.finrank_card_eq_lem]; exact hfd
  have hQf : aux_sym_11017 p ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have h_step_9062 : (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_step_35511
  refine ⟨h_step_13241.trans (h1.trans (h2.trans K.fld_2857)), one_le_pow₀ hP1, hQf.trans (h_step_9062.trans K.aux_sym_6155), ?_⟩
  have hsplit : (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p = aux_sym_11017 p * (aux_sym_1974 p : ℝ) := by
    unfold aux_sym_11017
    rw [← pow_succ, Nat.sub_add_cancel h_step_5156]
  rw [hsplit, mul_comm]
  have h_step_17208 : (0 : ℝ) ≤ aux_sym_11017 p := by linarith [one_le_pow₀ (n := ringHomDef_152 p - 1) hP1, show aux_sym_11017 p = (aux_sym_1974 p : ℝ) ^ (ringHomDef_152 p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 h_step_17208

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536
