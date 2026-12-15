module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma discr_abs_le_lem_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma abelian_heights_ne_zero_lem_170 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0) :
    jInv W / 1728 ≠ 0 ∧ jInv W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => core_arithmetic_eq_lem_23628 ?_⟩
  rw [jInv, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma discr_abs_le_of_finrank_lem_4 (hN : AbelianHeightsStruct40) {d : ℕ} {ε K : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 5) (hK : 0 ≤ K) (hA : SharpInequalityAt d ε K) {F : Type} [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) :
    (1 - 5 * ε) / 6 * naiveCurveHeight W ≤
      (1 + ε) * (logTameCond W + 9) + ((1 + ε) * (log |(discr F : ℝ)| / d) + K) := by
  have hD : 0 ≤ log |(discr F : ℝ)| / d :=
    div_nonneg (discr_abs_le_lem_6 F) (Nat.cast_nonneg d)
  have hB0 : 0 ≤ (1 + ε) * (log |(discr F : ℝ)| / d) + K := by positivity
  have hB : -(1 + ε) * log 2 ≤ (1 + ε) * (log |(discr F : ℝ)| / d) + K := by
    have h0 : 0 ≤ (1 + ε) * log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  refine hN F W ε _ hW hε0 hε hB fun h4 core_arithmetic_eq_lem_23628 => ?_
  have h1 := hA F hd _ (abelian_heights_ne_zero_lem_170 W hW h4 core_arithmetic_eq_lem_23628).1 (abelian_heights_ne_zero_lem_170 W hW h4 core_arithmetic_eq_lem_23628).2
  rw [mul_add] at h1
  linarith

private lemma abelian_heights_eq_lem_76 {e M T E K : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K)
    (h : (1 - 5 * (1 / (36 * e + 40 + 1))) / 6 * M ≤
      (1 + 1 / (36 * e + 40 + 1)) * (T + 9) + ((1 + 1 / (36 * e + 40 + 1)) * E + K)) :
    M ≤ (6 + 1 / (e + 1)) * (T + E) + (7 * K + 72) := by
  have ha : 0 < 36 * e + 40 + 1 := by linarith
  have he1 : 0 < e + 1 := by linarith
  have hl : (1 - 5 * (1 / (36 * e + 40 + 1))) / 6 * M =
      (36 * e + 36) * M / (6 * (36 * e + 40 + 1)) := by
    field_simp
    ring
  have hr : (1 + 1 / (36 * e + 40 + 1)) * (T + 9) + ((1 + 1 / (36 * e + 40 + 1)) * E + K) =
      (6 * (36 * e + 42) * (T + 9 + E) + 6 * (36 * e + 40 + 1) * K) /
        (6 * (36 * e + 40 + 1)) := by
    field_simp
    ring
  rw [hl, hr, div_le_div_iff_of_pos_right (by positivity)] at h
  have hg : (6 + 1 / (e + 1)) * (T + E) + (7 * K + 72) =
      (6 * (36 * e + 42) * (T + E) + (36 * e + 36) * (7 * K + 72)) / (36 * e + 36) := by
    field_simp
    ring
  rw [hg, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg he hK]

private lemma abelian_heights_eq_lem_1832 {e M H T E K L : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hL : L ≤ 8)
    (h : (1 - 5 * (1 / (3 * e + 7 + 1))) / 6 * M ≤
      (1 + 1 / (3 * e + 7 + 1)) * (T + 9) + ((1 + 1 / (3 * e + 7 + 1)) * E + K))
    (hH : 12 * H ≤ M + L) :
    H ≤ (1 / 2 + 1 / (e + 1)) * (T + E) + (2 * K + 15) := by
  have ha : 0 < 3 * e + 7 + 1 := by linarith
  have he1 : 0 < e + 1 := by linarith
  have hl : (1 - 5 * (1 / (3 * e + 7 + 1))) / 6 * M =
      (3 * e + 3) * M / (6 * (3 * e + 7 + 1)) := by
    field_simp
    ring
  have hr : (1 + 1 / (3 * e + 7 + 1)) * (T + 9) + ((1 + 1 / (3 * e + 7 + 1)) * E + K) =
      (6 * (3 * e + 9) * (T + 9 + E) + 6 * (3 * e + 7 + 1) * K) / (6 * (3 * e + 7 + 1)) := by
    field_simp
    ring
  rw [hl, hr, div_le_div_iff_of_pos_right (by positivity)] at h
  have hg : (1 / 2 + 1 / (e + 1)) * (T + E) + (2 * K + 15) =
      (6 * (3 * e + 9) * (T + E) + 36 * (e + 1) * (2 * K + 15)) / (36 * (e + 1)) := by
    field_simp
    ring
  rw [hg, le_div_iff₀ (by positivity)]
  have h3 : 0 ≤ 3 * e + 3 := by linarith
  have h_lt_hyp_1960 := mul_le_mul_of_nonneg_left hH h3
  have hL' := mul_le_mul_of_nonneg_left hL h3
  nlinarith [mul_nonneg he hK]

private lemma abelian_heights_le_lem_1044 : log (1729 : ℝ) ≤ 8 := by
  have h1 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  linarith

theorem abelian_heights_le_lem_352 : IsCoreArithmeticEqPred1798 := by
  intro hN hF C hC
  refine ⟨fun d m F _ _ hd W hW => ?_, fun d m F _ _ hd W hW => ?_⟩
  · have hK : (0 : ℝ) ≤ C d (szpiroIndex m) := Nat.cast_nonneg _
    have ht : ((szpiroIndex m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [szpiroIndex]
    have hA := hC d (szpiroIndex m)
    rw [ht] at hA
    have hε0 : (0 : ℝ) < 1 / (36 * (m : ℝ) + 40 + 1) := by positivity
    have hε : 1 / (36 * (m : ℝ) + 40 + 1) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h := discr_abs_le_of_finrank_lem_4 hN hε0 hε hK hA hd W hW
    have h' := abelian_heights_eq_lem_76 (Nat.cast_nonneg m) hK h
    simp only [szpiroFieldSharpConst]
    push_cast
    linarith
  · have hK : (0 : ℝ) ≤ C d (abelianHeightsDef_130 m) := Nat.cast_nonneg _
    have ht : ((abelianHeightsDef_130 m : ℕ) : ℝ) = 3 * (m : ℝ) + 7 := by
      simp [abelianHeightsDef_130]
    have hA := hC d (abelianHeightsDef_130 m)
    rw [ht] at hA
    have hε0 : (0 : ℝ) < 1 / (3 * (m : ℝ) + 7 + 1) := by positivity
    have hε : 1 / (3 * (m : ℝ) + 7 + 1) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h := discr_abs_le_of_finrank_lem_4 hN hε0 hε hK hA hd W hW
    have h' := abelian_heights_eq_lem_1832 (Nat.cast_nonneg m) hK abelian_heights_le_lem_1044 h (hF F W hW)
    simp only [abelianHeightsDef_710]
    push_cast
    linarith

end Corollaries
