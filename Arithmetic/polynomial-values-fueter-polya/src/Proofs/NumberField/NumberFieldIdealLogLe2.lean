module
public import Proofs.NumberField.NumberFieldPlaceValuationEq8
public import Proofs.NumberField.NumberFieldNeZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem ideal_log_le_of_number_field_lem_4 {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hN : 0 < N)
    (hg : ∀ w, 0 ≤ g w) (h_step_9445 : ∀ w, auxDef_1645 p A N ρ j₁ j₂ w (g w)) :
    (N : ℝ) * ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ᶠ w, (aux_sym_7900 w ρ : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (A / p : ℝ) * (∑ᶠ w, max 0 (-(aux_sym_7900 w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) +
          ∑ᶠ w, max 0 (-(aux_sym_7900 w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ)) := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 L)) :=
    ((ne_zero_of_number_field_lem_9 ρ).union ((ne_zero_of_number_field_lem_9 j₁).union
      (ne_zero_of_number_field_lem_9 j₂))).toFinset with hS
  have hoff : ∀ w, w ∉ S → aux_sym_7900 w ρ = 0 ∧ aux_sym_7900 w j₁ = 0 ∧ aux_sym_7900 w j₂ = 0 := by
    intro w hw
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_not] at hw
    exact hw
  have hg0 : ∀ w, w ∉ S → g w = 0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hoff w hw
    have h := h_step_9445 w
    simp only [auxDef_1645, auxDef_9287, h1, h2, h3, Int.cast_zero, min_self, add_zero,
      mul_zero, zero_add] at h
    have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN
    have : g w ≤ 0 := by nlinarith [hg w]
    exact le_antisymm this (hg w)
  have hsupp : ∀ f : HeightOneSpectrum (𝓞 L) → ℝ, (∀ w, w ∉ S → f w = 0) →
      Function.support f ⊆ (S : Set _) := by
    intro f hf w hw
    by_contra h
    exact hw (hf w h)
  rw [finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [hg0 w hw]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.2]),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hl := (ideal_log_lt_lem_2 w).le
  have h := h_step_9445 w
  simp only [auxDef_1645, auxDef_9287] at h
  have hm : ∀ a : ℝ, min 0 a = -max 0 (-a) := fun a => by
    rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_left (neg_nonpos.mpr ha), neg_zero]
    · rw [min_eq_right ha, max_eq_right (neg_nonneg.mpr ha), neg_neg]
  rw [hm, hm] at h
  have hc : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hl]

end AuxNs3019
