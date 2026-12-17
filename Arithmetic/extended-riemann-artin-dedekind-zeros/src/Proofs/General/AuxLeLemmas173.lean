module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
namespace AuxNs2298

theorem aux_le_lem_2934 {c R aux_sym_3464 N : ℝ} {d Ω t q aux_sym_10647 : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (h_step_11261 : 1 ≤ aux_sym_3464)
    (hN : 0 < N) (ht : c * aux_sym_3464 ≤ t) (ht' : (t : ℝ) < c * aux_sym_3464 + 1) (h_step_40307 : 2 * t < Ω) (hq : 0 < q)
    (h_step_30864 : 0 < aux_sym_10647) :
    (d : ℝ) * ⌊c ^ 3 * R * aux_sym_10647⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * aux_sym_10647 / q + R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647 + aux_sym_3464 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h_step_12408 : (0 : ℝ) < R := by linarith
  have h_step_20010 : (0 : ℝ) < aux_sym_3464 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_step_10897 : (0 : ℝ) < aux_sym_10647 := by exact_mod_cast h_step_30864
  have h_step_16669 : (2 : ℝ) * t < Ω := by exact_mod_cast h_step_40307
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_step_16064 : (0 : ℝ) < Ω := by linarith
  have h_step_8279 : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have aux_sym_514 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have h_step_21260 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have h_step_803 : 1 ≤ c * aux_sym_3464 := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * aux_sym_10647⌋₊ / q ≤ 10 * c ^ 5 * (R * aux_sym_10647 / q) := by
    rw [show 10 * c ^ 5 * (R * aux_sym_10647 / q) = 10 * c ^ 5 * (R * aux_sym_10647) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * aux_sym_10647⌋₊ : ℝ) ≤ c ^ 3 * R * aux_sym_10647 := Nat.floor_le (by positivity)
    have h_step_30612 : (0 : ℝ) < R * aux_sym_10647 := mul_pos h_step_12408 h_step_10897
    calc (d : ℝ) * ⌊c ^ 3 * R * aux_sym_10647⌋₊ ≤ c * (c ^ 3 * R * aux_sym_10647) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * aux_sym_10647) := by ring
      _ ≤ 10 * c ^ 5 * (R * aux_sym_10647) := mul_le_mul_of_nonneg_right (by linarith) h_step_30612.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647) = 10 * c ^ 5 * R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647 by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * aux_sym_3464) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) h_step_16064.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * aux_sym_3464) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * aux_sym_3464)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * aux_sym_3464) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + aux_sym_3464) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (aux_sym_3464 / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have h_step_28292 : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have aux_sym_3668 : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow aux_sym_3668 d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := h_step_28292.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * aux_sym_3464 / Ω := by
      rw [le_div_iff₀ h_step_16064]
      have hc1 : c * 1 ≤ c * (c * aux_sym_3464) := mul_le_mul_of_nonneg_left h_step_803 hc0.le
      have hct : c * t ≤ c * (c * aux_sym_3464 + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * aux_sym_3464 := by nlinarith
    have hfin : 8 * c ^ 2 * aux_sym_3464 / Ω ≤ 10 * c ^ 5 * (aux_sym_3464 / Ω) := by
      rw [show 10 * c ^ 5 * (aux_sym_3464 / Ω) = 10 * c ^ 5 * aux_sym_3464 / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_514 h_step_20010.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * aux_sym_10647 / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647) +
        10 * c ^ 5 * (aux_sym_3464 / Ω) := by linarith
    _ = _ := by ring

theorem aux_le_lem_4758 {c R aux_sym_3464 : ℝ} {Ω t q aux_sym_10647 : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (h_step_11261 : 1 ≤ aux_sym_3464)
    (ht' : (t : ℝ) < c * aux_sym_3464 + 1) (h_step_54887 : 1 ≤ Ω) (h_step_40307 : Ω ≤ 2 * t) (hq : 0 < q) (h_step_30864 : 0 < aux_sym_10647) :
    1 ≤ 10 * c ^ 5 * (R * aux_sym_10647 / q + R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647 + aux_sym_3464 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h_step_20010 : (0 : ℝ) < aux_sym_3464 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_step_10897 : (0 : ℝ) < aux_sym_10647 := by exact_mod_cast h_step_30864
  have h_step_16064 : (0 : ℝ) < Ω := by exact_mod_cast h_step_54887
  have h_step_27742 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast h_step_40307
  have h_step_803 : 1 ≤ c * aux_sym_3464 := by nlinarith
  have h_step_21260 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have h_step_8424 : c * aux_sym_3464 ≤ c ^ 5 * aux_sym_3464 := mul_le_mul_of_nonneg_right h_step_21260 h_step_20010.le
  have h_step_32547 : (Ω : ℝ) ≤ 10 * c ^ 5 * aux_sym_3464 := by linarith
  have h_step_7688 : 1 ≤ 10 * c ^ 5 * (aux_sym_3464 / Ω) := by
    rw [show 10 * c ^ 5 * (aux_sym_3464 / Ω) = 10 * c ^ 5 * aux_sym_3464 / Ω by ring, le_div_iff₀ h_step_16064]
    linarith
  have hA : (0 : ℝ) ≤ R * aux_sym_10647 / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647 := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (aux_sym_3464 / Ω) := h_step_7688
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end AuxNs2298
end aux_sym_9833.Field
