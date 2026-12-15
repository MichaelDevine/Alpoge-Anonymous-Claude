module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma log_height_le_lem_88 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma discr_log_abs_le_lem_26 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma abelian_heights_le_lem_754 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem abelian_heights_eq_lem_1500 : IsArtinGaloisEqPred534 := by
  intro hR hT A hA F _ _ W p hΔ hp h_le_hyp_10920 h_eq_hyp_6070
  have h_step_hyp_45532 := hA (finrank ℚ F) F rfl W hΔ
  have h_step_hyp_31214 := hR F W p hΔ hp (by omega) h_eq_hyp_6070
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := discr_log_abs_le_lem_26 (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (jInv W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_le_hyp_10920
  have h_eq_hyp_7502 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_eq_hyp_9598 := mul_le_mul_of_nonneg_right h_eq_hyp_7502 (log_height_le_lem_88 (jInv W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (logMinDisc W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have h_coeff_nat_deg_eq_hyp : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [abelianHeightsDef_430, abelianHeightsDef_706, Nat.cast_ofNat] at h_step_hyp_31214 ⊢
  push_cast
  linarith [abelian_heights_le_lem_754]

end Corollaries.AbelianHeightsNs352
