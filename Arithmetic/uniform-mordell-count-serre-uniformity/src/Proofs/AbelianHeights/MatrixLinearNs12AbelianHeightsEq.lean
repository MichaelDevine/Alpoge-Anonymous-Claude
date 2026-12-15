module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma abelian_heights_eq_lem_756 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x * y) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w y := by
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma abelian_heights_eq_lem_1848 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x / y) = valPrimeSpectrumDef_6 w x - valPrimeSpectrumDef_6 w y := by
  unfold valPrimeSpectrumDef_6
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma abelian_heights_eq_lem_2252 (x : L) (n : ℕ) : valPrimeSpectrumDef_6 w (x ^ n) = n * valPrimeSpectrumDef_6 w x := by
  unfold valPrimeSpectrumDef_6
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma val_eq_zero_lem_24 : valPrimeSpectrumDef_6 w (0 : L) = 0 := by
  unfold valPrimeSpectrumDef_6
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma val_ne_zero_lem_110 {x : L} (hx : w.valuation L x = 1) : valPrimeSpectrumDef_6 w x = 0 := by
  unfold valPrimeSpectrumDef_6
  rw [hx, WithZero.log_one, neg_zero]

private lemma val_iff_lem_368 {x : L} (hx : x ≠ 0) : 0 < valPrimeSpectrumDef_6 w x ↔ w.valuation L x < 1 := by
  unfold valPrimeSpectrumDef_6
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma val_le_lem_170 (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, core_arithmetic_eq_lem_23628]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have h_eq_hyp_9622 : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', h_eq_hyp_9622, one_pow, one_pow,
    one_mul]

private lemma abelian_heights_eq_zero_of_val_lem_6 {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ)) :
    3 * valPrimeSpectrumDef_6 w c₄ - valPrimeSpectrumDef_6 w Δ = valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ) ∧ 2 * valPrimeSpectrumDef_6 w c₆ - valPrimeSpectrumDef_6 w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, val_eq_zero_lem_24] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (val_iff_lem_368 w hj).1 hpos
  have zmodDef_48 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have h_ne_zero_hyp_1800 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at zmodDef_48
    exact zero_ne_one zmodDef_48
  have hb := val_ne_zero_lem_110 w zmodDef_48
  rw [hsub, abelian_heights_eq_lem_1848 w (pow_ne_zero _ h_ne_zero_hyp_1800) hΔ, abelian_heights_eq_lem_2252] at hb
  rw [abelian_heights_eq_lem_1848 w (pow_ne_zero _ hc₄) hΔ, abelian_heights_eq_lem_2252]
  push_cast at hb ⊢
  constructor <;> linarith

theorem abelian_heights_eq_lem_604 : IsPrimeSumExistsPred10 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy core_arithmetic_eq_lem_23628 hj hk hN
  have hunit := val_le_lem_170 w core_arithmetic_eq_lem_23628
  have hN' : valPrimeSpectrumDef_6 w (y ^ 24 / Δ ^ (2 * k)) = 24 * valPrimeSpectrumDef_6 w y - (2 * k : ℕ) * valPrimeSpectrumDef_6 w Δ := by
    rw [abelian_heights_eq_lem_1848 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), abelian_heights_eq_lem_2252, abelian_heights_eq_lem_2252]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold primeSpectrumDef_68
  split_ifs with hB hA₁ hA₂
  · have h_ne_zero_hyp_1800 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, val_eq_zero_lem_24] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold valPrimeSpectrumDef_6 at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have h_step_hyp_16642 : valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have h₁ := (val_iff_lem_368 w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm coeff_ne_zero_of_val_lem))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) hΔ
      have h₂ := (val_iff_lem_368 w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, abelian_heights_eq_lem_1848 w (pow_ne_zero _ h_ne_zero_hyp_1800) hΔ, abelian_heights_eq_lem_2252] at hB
    rw [abelian_heights_eq_lem_1848 w (pow_ne_zero _ hc₄) hΔ, abelian_heights_eq_lem_2252] at h_step_hyp_16642
    push_cast at hB h_step_hyp_16642
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := abelian_heights_eq_zero_of_val_lem_6 w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := abelian_heights_eq_zero_of_val_lem_6 w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end Arithmetic2.Variants.MatrixLinearNs12
