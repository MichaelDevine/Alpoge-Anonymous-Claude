module
public import Proofs.Measure.MeasureZmodDistDefs2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957

open aux_sym_9833

theorem aux_le_lem_7825 (sc : AuxStruct286) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  exact h7.trans (sc.aux_sym_7862 P hP).2

theorem aux_lem_15531 {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hcc : c ≤ c') (h : aux_sym_4585 c' sc g sc.T) :
    aux_sym_4585 c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have aux_sym_5406 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have h_step_49283 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have h_step_48525 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ h_step_48525 hcc
  refine ⟨h1, h2, h_step_13241.trans h3, aux_sym_5406.trans h4, aux_sym_5406.trans h5, aux_sym_10106, ?_, h_step_21241⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 c) h_step_13241
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem aux_lem_11334 {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hcc : c ≤ c') (h : AuxNs1240 c' sc g) : AuxNs1240 c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos aux_sym_4786 c) (pow_le_pow_right₀ hT hcc)), hβ⟩, aux_lem_15531 hcc hw⟩

end aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957
