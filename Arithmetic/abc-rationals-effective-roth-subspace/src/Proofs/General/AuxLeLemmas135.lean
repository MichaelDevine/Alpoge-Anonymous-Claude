import Proofs.NumberField.NumberFieldPlaceMatrixDefs4

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380

theorem aux_le_lem_10343 {N q d t : ℕ} {S E h_step_4222 h_step_52782 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (aux_sym_5952 : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + aux_sym_5748 N q d t) - aux_sym_9521 N q t * S - d * N * aux_decl_901 N
        q - d) * J ≤ h_step_4222)
    (hu : aux_sym_9521 N q t * E - aux_sym_9521 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * aux_decl_901 N q * J ≤ h_step_52782)
    (hx : h_step_4222 + h_step_52782 ≤ x) :
    ((d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + aux_sym_5748 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (aux_sym_9521 N q t : ℝ) = 16 * N * aux_decl_901 N q * ((t : ℝ) + 1) := by
    simp only [aux_sym_9521]; push_cast; ring
  have h_step_49251 : (1 : ℝ) ≤ aux_decl_901 N q := by
    have : 0 < aux_decl_901 N q := by unfold aux_decl_901; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (aux_sym_9521 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ aux_sym_9521 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (aux_sym_9521 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * aux_decl_901 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (aux_sym_9521 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * aux_decl_901 N q * d * J := by
    rw [hl]; field_simp; ring
  have h_step_38299 : (2 : ℝ) ≤ N * aux_decl_901 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * aux_decl_901 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right h_step_38299 (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem aux_lem_26198 : auxDef_5685 := by
  intro N q d t u S E h_step_4222 h_step_52782 x J hN hd aux_sym_5952 hvol hψ hu hx
  have h_step_2030 := aux_le_lem_10343 hN hd aux_sym_5952 hvol hψ hu hx
  have hT : (1 : ℝ) ≤ aux_sym_8498 N q d t := by
    have : 0 < aux_sym_8498 N q d t := by unfold aux_sym_8498; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ aux_sym_825 N q d t u := by
    have : 0 < aux_sym_825 N q d t u := by unfold aux_sym_825; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + aux_sym_5748 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ aux_sym_5952]; exact h_step_2030
  have aux_sym_6640 : 1 / (aux_sym_825 N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ aux_sym_8498 N q d t)
  refine ⟨by simp only [aux_sym_4089]; positivity, ?_⟩
  simp only [aux_sym_4089, auxDef_1114]
  nlinarith [hm, aux_sym_6640, hT]

end aux_sym_4781.AuxNs4098.AuxNs2724
