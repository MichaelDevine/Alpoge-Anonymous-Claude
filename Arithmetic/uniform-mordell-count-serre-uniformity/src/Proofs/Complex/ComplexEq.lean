module
public import Proofs.NumberField.NumberFieldMvpolyPoly66

public section

noncomputable section

namespace AuxNs3019

open Complex

private lemma eq_of_complex_lem_125 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma eq_of_complex_lem_940 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have aux_sym_8919 := eq_of_complex_lem_125 h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at aux_sym_8919 ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * aux_sym_8919

private lemma aux_eq_lem_16239 {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (aux_sym_6739 : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, h_step_19041⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨h_step_55068, h_step_4182⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨h_step_44522, h_step_14998⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ h_step_19041
  have h_step_48034 := eq_of_complex_lem_125 hq₁ hq₂
  have h_step_30340 := eq_of_complex_lem_125 h_step_19041 h_step_4182
  have hsq := eq_of_complex_lem_940 h_step_19041 h_step_4182
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - h_step_55068) / 2
  have aux_sym_8200 : (((q₁ + q₃ - h_step_44522) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ h_step_19041 h_step_14998
    simp only [sub_re, sub_im] at h_step_14998
    push_cast
    rw [← h_step_48034, ← h_step_30340]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - h_step_44522) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, aux_sym_8200]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [h_step_48034]
  · simpa using ht'.symm

theorem aux_lem_2186 : complexDef_365 := by
  rintro S hS h0 h1 ⟨w, hw, aux_sym_6739⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v aux_sym_6589
    obtain ⟨t, ht⟩ := hS u hu v aux_sym_6589
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, h_step_19041⟩ := hT w hw 0 h0
  obtain ⟨h_step_55068, h_step_4182⟩ := hT w hw 1 h1
  rw [sub_zero] at h_step_19041
  set k : ℚ := q₃ - ((1 + q₃ - h_step_55068) / 2) ^ 2
  have hsq : w.im ^ 2 = k := eq_of_complex_lem_940 h_step_19041 h_step_4182
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 aux_sym_6739).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := aux_eq_lem_16239 hT h0 h1 hw aux_sym_6739 hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end AuxNs3019
