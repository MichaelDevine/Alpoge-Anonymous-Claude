module

public import Proofs.AbelianHeights.PrimeSpectrumFin
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred36

noncomputable section

namespace Arithmetic2.AbelianHeights

public theorem core_arithmetic_prop_lem_3686 :
    IsArtinGaloisEqPred802 := by
  intro hE hH L' K' _ _ _ _ δ l hl F O h_step_hyp_16378 hfin hδ h_mem_hyp_4050 h_step_hyp_46262 D hDF diff_on_diff_exists_lem_8 x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, h_step_hyp_29690, h_le_hyp_11480, h_step_hyp_9452, h_step_hyp_23050, h_supp_eq_hyp_34, h_step_hyp_18414, h_step_hyp_11288, h_log_hyp_500⟩ :=
    hE L' K' F O h_step_hyp_16378 hfin D hDF diff_on_diff_exists_lem_8
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← h_step_hyp_29690]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 h_mem_hyp_4050
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_step_hyp_46262
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ h_step_hyp_9452 h_step_hyp_23050 h_supp_eq_hyp_34 (h_step_hyp_18414.trans hδ) hl₁ hl₁' D₁ h_step_hyp_11288 h_log_hyp_500
    (algebraMap K' K₁ x) hx₁
  rwa [h_le_hyp_11480, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end Arithmetic2.AbelianHeights
