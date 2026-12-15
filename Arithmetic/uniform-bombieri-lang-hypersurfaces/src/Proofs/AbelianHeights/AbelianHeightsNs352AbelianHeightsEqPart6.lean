module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open WeierstrassCurve

private theorem abelian_heights_eq_zero_lem_224 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) : 0 < normDef W := by
  rcases eq_or_ne W.c₄ 0 with h₄ | h₄
  · have h₆ : W.c₆ ≠ 0 := by
      rintro h₆
      apply hΔ
      have h := W.c_relation
      rw [h₄, h₆] at h
      simpa using h
    exact lt_max_of_lt_right (pow_pos (norm_pos_iff.2 h₆) 2)
  · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.2 h₄) 3)

private theorem norm_le_lem_422 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) :
    normDef W ≤ 1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
  have hM : 1 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have hD : 0 ≤ ‖W.Δ‖ := norm_nonneg _
  have h₄ : ‖W.c₄‖ ^ 3 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
    have h : ‖W.c₄‖ ^ 3 = ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
      rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ hΔ]
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  have h₆ : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have h : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, h]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖1728 * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by rw [norm_pow, norm_mul]; norm_num
  have h_step_hyp_43588 : ‖W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := le_mul_of_one_le_left hD hM
  exact max_le (by nlinarith) (by nlinarith)

theorem abelian_heights_eq_lem_586 : IsArtinGaloisEqPred420 := by
  intro hU hR hC₀ h_step_hyp_47336 W p T hΔ hp hp3 hT
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨L', h_step_hyp_58898, hL'⟩ := hR W L p T hΔ hL hp hp3 hT
  have hS := abelian_heights_eq_zero_lem_224 hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 < normDef W ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hS _
  have h_eq_hyp_9534 : (normDef W ^ (-(1 / 12 : ℝ))) ^ 12 = (normDef W)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have h_step_hyp_61588 : ∀ ω ∈ L'.lattice, ω ≠ 0 → normDef W ^ (-(1 / 12 : ℝ)) / p ≤ ‖ω‖ := by
    intro ω hω h_step_hyp_2520
    have h := h_step_hyp_47336 W L hL _ (h_step_hyp_58898 ω hω) (mul_ne_zero (by exact_mod_cast hp.ne_zero) h_step_hyp_2520)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [div_le_iff₀ hp0]
    linarith
  have hdisc : ‖abelianHeightsDef_48 L'‖ ≤ (artinGaloisDef_574 : ℝ) * (p : ℝ) ^ 12 * normDef W :=
    calc ‖abelianHeightsDef_48 L'‖
        ≤ (artinGaloisDef_574 : ℝ) / (normDef W ^ (-(1 / 12 : ℝ)) / p) ^ 12 :=
          hC₀ L' _ (div_pos ha hp0) h_step_hyp_61588
      _ = (artinGaloisDef_574 : ℝ) * (p : ℝ) ^ 12 * normDef W := by
          rw [div_pow, h_eq_hyp_9534, div_div_eq_mul_div, div_inv_eq_mul]
  have hconst : 1729 * (artinGaloisDef_574 : ℝ) ≤ artinGaloisDef_1194 := by
    norm_num [artinGaloisDef_574, artinGaloisDef_1194]
  have h_lt_hyp_2000 : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have h : 1 * ‖W.Δ‖ ≤ (artinGaloisDef_1194 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
      ‖abelianHeightsDef_502 W p T‖ * ‖W.Δ‖ :=
    calc 1 * ‖W.Δ‖ = ‖abelianHeightsDef_48 L'‖ * ‖abelianHeightsDef_502 W p T‖ := by
          rw [one_mul, ← norm_mul, hL']
      _ ≤ (artinGaloisDef_574 : ℝ) * (p : ℝ) ^ 12 * normDef W * ‖abelianHeightsDef_502 W p T‖ := by gcongr
      _ ≤ (artinGaloisDef_574 : ℝ) * (p : ℝ) ^ 12 * (1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖) *
          ‖abelianHeightsDef_502 W p T‖ := by gcongr; exact norm_le_lem_422 hΔ
      _ = 1729 * (artinGaloisDef_574 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
          ‖abelianHeightsDef_502 W p T‖ * ‖W.Δ‖ := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right h h_lt_hyp_2000

end Corollaries.AbelianHeightsNs352
