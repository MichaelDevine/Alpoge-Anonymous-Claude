module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma aux_eq_lem_3936 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x * y) = aux_sym_7900 w x + aux_sym_7900 w y := by
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_9510 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x / y) = aux_sym_7900 w x - aux_sym_7900 w y := by
  unfold aux_sym_7900
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_11676 (x : L) (n : ℕ) : aux_sym_7900 w (x ^ n) = n * aux_sym_7900 w x := by
  unfold aux_sym_7900
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma aux_eq_zero_lem_2132 : aux_sym_7900 w (0 : L) = 0 := by
  unfold aux_sym_7900
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma aux_eq_zero_lem_2031 {x : L} (hx : w.valuation L x = 1) : aux_sym_7900 w x = 0 := by
  unfold aux_sym_7900
  rw [hx, WithZero.log_one, neg_zero]

private lemma aux_iff_lem_1546 {x : L} (hx : x ≠ 0) : 0 < aux_sym_7900 w x ↔ w.valuation L x < 1 := by
  unfold aux_sym_7900
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma aux_eq_lem_9681 (aux_sym_10106 : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, aux_sym_10106]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have h_step_54981 : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', h_step_54981, one_pow, one_pow,
    one_mul]

private lemma aux_eq_zero_lem_1774 {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < aux_sym_7900 w (c₄ ^ 3 / Δ)) :
    3 * aux_sym_7900 w c₄ - aux_sym_7900 w Δ = aux_sym_7900 w (c₄ ^ 3 / Δ) ∧ 2 * aux_sym_7900 w c₆ - aux_sym_7900 w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, aux_eq_zero_lem_2132] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (aux_iff_lem_1546 w hj).1 hpos
  have aux_sym_1515 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have h_step_48336 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at aux_sym_1515
    exact zero_ne_one aux_sym_1515
  have hb := aux_eq_zero_lem_2031 w aux_sym_1515
  rw [hsub, aux_eq_lem_9510 w (pow_ne_zero _ h_step_48336) hΔ, aux_eq_lem_11676] at hb
  rw [aux_eq_lem_9510 w (pow_ne_zero _ hc₄) hΔ, aux_eq_lem_11676]
  push_cast at hb ⊢
  constructor <;> linarith

theorem aux_lem_6208 : auxDef_9910 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy aux_sym_10106 hj hk hN
  have hunit := aux_eq_lem_9681 w aux_sym_10106
  have hN' : aux_sym_7900 w (y ^ 24 / Δ ^ (2 * k)) = 24 * aux_sym_7900 w y - (2 * k : ℕ) * aux_sym_7900 w Δ := by
    rw [aux_eq_lem_9510 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), aux_eq_lem_11676, aux_eq_lem_11676]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold auxDef_14068
  split_ifs with hB hA₁ hA₂
  · have h_step_48336 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, aux_eq_zero_lem_2132] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold aux_sym_7900 at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have h_step_14654 : aux_sym_7900 w (c₄ ^ 3 / Δ) = 0 := by
      by_contra aux_sym_8036
      have h₁ := (aux_iff_lem_1546 w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm aux_sym_8036))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ h_step_48336) hΔ
      have h₂ := (aux_iff_lem_1546 w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, aux_eq_lem_9510 w (pow_ne_zero _ h_step_48336) hΔ, aux_eq_lem_11676] at hB
    rw [aux_eq_lem_9510 w (pow_ne_zero _ hc₄) hΔ, aux_eq_lem_11676] at h_step_14654
    push_cast at hB h_step_14654
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := aux_eq_zero_lem_1774 w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := aux_eq_zero_lem_1774 w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end aux_sym_5167.AuxNs105.aux_sym_66
