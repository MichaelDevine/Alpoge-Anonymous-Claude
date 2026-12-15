module
public import Proofs.AbelianHeights.CorollariesWittSubspaceNs508

public section

noncomputable section

namespace Corollaries

open Complex

private lemma core_arithmetic_eq_lem_2780 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma core_arithmetic_eq_lem_21546 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 := core_arithmetic_eq_lem_2780 h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at core_arithmetic_eq_of_has_deriv_lem_2 ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * core_arithmetic_eq_of_has_deriv_lem_2

private lemma finrank_sum_eq_lem_14 {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (core_arithmetic_eq_of_has_deriv_lem : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, h_le_hyp_5302⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨h_step_hyp_62198, h_dvd_hyp_12⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨h_step_hyp_50294, h_step_hyp_17008⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ h_le_hyp_5302
  have h_eq_hyp_8380 := core_arithmetic_eq_lem_2780 hq₁ hq₂
  have h_eq_hyp_5242 := core_arithmetic_eq_lem_2780 h_le_hyp_5302 h_dvd_hyp_12
  have hsq := core_arithmetic_eq_lem_21546 h_le_hyp_5302 h_dvd_hyp_12
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - h_step_hyp_62198) / 2
  have mvpoly_poly_tot_deg_le_lem_206 : (((q₁ + q₃ - h_step_hyp_50294) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ h_le_hyp_5302 h_step_hyp_17008
    simp only [sub_re, sub_im] at h_step_hyp_17008
    push_cast
    rw [← h_eq_hyp_8380, ← h_eq_hyp_5242]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - h_step_hyp_50294) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, mvpoly_poly_tot_deg_le_lem_206]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [h_eq_hyp_8380]
  · simpa using ht'.symm

theorem core_arithmetic_exists_lem_100 : IsAbelianHeightsExistsPred156 := by
  rintro S hS h0 h1 ⟨w, hw, core_arithmetic_eq_of_has_deriv_lem⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v core_arithmetic_eq_lem_15176
    obtain ⟨t, ht⟩ := hS u hu v core_arithmetic_eq_lem_15176
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, h_le_hyp_5302⟩ := hT w hw 0 h0
  obtain ⟨h_step_hyp_62198, h_dvd_hyp_12⟩ := hT w hw 1 h1
  rw [sub_zero] at h_le_hyp_5302
  set k : ℚ := q₃ - ((1 + q₃ - h_step_hyp_62198) / 2) ^ 2
  have hsq : w.im ^ 2 = k := core_arithmetic_eq_lem_21546 h_le_hyp_5302 h_dvd_hyp_12
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 core_arithmetic_eq_of_has_deriv_lem).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := finrank_sum_eq_lem_14 hT h0 h1 hw core_arithmetic_eq_of_has_deriv_lem hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end Corollaries
