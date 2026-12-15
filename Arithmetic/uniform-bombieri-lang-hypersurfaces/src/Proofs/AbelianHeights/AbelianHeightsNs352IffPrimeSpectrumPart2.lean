module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma val_iff_of_prime_spectrum_lem_24 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    valPrimeSpectrumDef_6 v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [valPrimeSpectrumDef_6, hx]
  · rw [valPrimeSpectrumDef_6, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma abelian_heights_le_lem_664 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ valPrimeSpectrumDef_6 v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [valPrimeSpectrumDef_6, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma sum_le_lem_1416 {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma abs_le_of_prime_norm_lem (hsum : WittSubspaceNs128) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (h_step_hyp_30152 : ∀ w, IsPrimeSpectrumPropPred p j ρ w)
    (h_eq_hyp_2418 : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    IsPrimeSpectrumIdealNormIdealLtPred2 j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨h_step_hyp_20038, -, h_step_hyp_12132⟩ := hsum F j
  obtain ⟨h_step_hyp_30334, h_sum_hyp_206, -⟩ := hsum F ρ
  obtain ⟨h_eq_hyp_2570, h_eq_hyp_1546, -⟩ := hsum F 6
  have h_eq_hyp_1546 := h_eq_hyp_1546 (by norm_num)
  have h_sum_hyp_206 := h_sum_hyp_206 hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((h_step_hyp_20038.union h_step_hyp_30334).union h_eq_hyp_2570).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → valPrimeSpectrumDef_6 v j ≠ 0 ∨ valPrimeSpectrumDef_6 v ρ ≠ 0 ∨ valPrimeSpectrumDef_6 v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v core_arithmetic_eq_lem_15176 => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v core_arithmetic_eq_lem_15176 with h | h | h <;> tauto
  have h_sum_hyp_24 : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if valPrimeSpectrumDef_6 v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← val_iff_of_prime_spectrum_lem_24]
    refine hS _ fun v core_arithmetic_eq_lem_15176 => Or.inl ?_
    split_ifs at core_arithmetic_eq_lem_15176 with h
    · exact h.ne
    · exact absurd rfl core_arithmetic_eq_lem_15176
  have h_sum_hyp_98 : ∑ᶠ v, max (-(valPrimeSpectrumDef_6 v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(valPrimeSpectrumDef_6 v j : ℝ)) 0 * L v :=
    hS _ fun v core_arithmetic_eq_lem_15176 => Or.inl fun h => core_arithmetic_eq_lem_15176 (by simp [h])
  have h_sum_hyp_120 : ∑ᶠ v, (valPrimeSpectrumDef_6 v ρ : ℝ) * L v = ∑ v ∈ S, (valPrimeSpectrumDef_6 v ρ : ℝ) * L v :=
    hS _ fun v core_arithmetic_eq_lem_15176 => Or.inr (Or.inl fun h => core_arithmetic_eq_lem_15176 (by simp [h]))
  have h_sum_hyp_366 : ∑ᶠ v, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * L v = ∑ v ∈ S, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * L v :=
    hS _ fun v core_arithmetic_eq_lem_15176 => Or.inr (Or.inr fun h => core_arithmetic_eq_lem_15176 (by simp [h]))
  have matrix_linear_exists_lem_288 : ∀ v, ((p : ℝ) + 1) * (if valPrimeSpectrumDef_6 v j < 0 then L v else 0) ≤
      2 * (max (-(valPrimeSpectrumDef_6 v j : ℝ)) 0 * L v) - (valPrimeSpectrumDef_6 v ρ : ℝ) * L v +
        12 * (p - 1) * ((valPrimeSpectrumDef_6 v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (sum_le_lem_1416 hp (abelian_heights_le_lem_664 v) (h_step_hyp_30152 v).1 (h_step_hyp_30152 v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => matrix_linear_exists_lem_288 v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← h_sum_hyp_24, ← h_sum_hyp_98, ← h_sum_hyp_120, ← h_sum_hyp_366, h_eq_hyp_1546, h_sum_hyp_206] at key
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have core_arithmetic_eq_lem_23628 : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using h_eq_hyp_2418 σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have diff_on_diff_exists_lem_8 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at diff_on_diff_exists_lem_8
    push_cast at diff_on_diff_exists_lem_8
    linarith
  have h_step_hyp_53074 : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have h_step_hyp_4242 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h_log_le_hyp_966 : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_eq_hyp_1320 : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have h_det_mem_hyp := mul_le_mul_of_nonneg_left hK hd.le
  rw [core_arithmetic_eq_lem_23628] at key
  rw [IsPrimeSpectrumIdealNormIdealLtPred2, ht, ← h_abs_hyp_130, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma abs_le_lem_48 :
    |log (artinGaloisDef_1194 : ℝ)| + 12 + 12 * log 6 ≤ abelianHeightsDef_430 := by
  have h_le_hyp_9790 : log (artinGaloisDef_1194 : ℝ) = 62 * log 2 := by
    rw [artinGaloisDef_1194, Nat.cast_pow, Real.log_pow]
    norm_num
  have core_arithmetic_eq_lem_23628 : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at core_arithmetic_eq_lem_23628
  have h2 := Real.log_two_lt_d9
  rw [h_le_hyp_9790, abs_of_pos (by positivity), abelianHeightsDef_430]
  push_cast at core_arithmetic_eq_lem_23628 ⊢
  linarith

theorem abelian_heights_eq_lem_2664 : IsArtinGaloisEqPred270 := by
  intro hsum F _ _ p j ρ hp _ hρ h_step_hyp_30152 h_eq_hyp_2418
  refine (abs_le_of_prime_norm_lem hsum hp hρ h_step_hyp_30152 h_eq_hyp_2418).trans ?_
  gcongr
  exact abs_le_lem_48

end Corollaries.AbelianHeightsNs352
