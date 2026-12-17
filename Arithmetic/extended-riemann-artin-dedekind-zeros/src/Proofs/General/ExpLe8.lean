module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs316.AuxNs4444

theorem exp_le_lem_305 {η aux_sym_924 : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 50) (h_step_569 : η⁻¹ ≤ aux_sym_924) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * aux_sym_924 * (1 - Real.exp (-η)) := by
  have aux_sym_5187 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_step_9279 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have h_step_51153 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h_step_51153 h_step_25833.le
  have h_step_32919 : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have h_step_25402 : 1 ≤ aux_sym_924 * η := by
    have := mul_le_mul_of_nonneg_right h_step_569 h_step_25833.le
    rwa [inv_mul_cancel₀ h_step_25833.ne'] at this
  have h_step_17601 : 0 ≤ aux_sym_924 := le_trans (inv_pos.mpr h_step_25833).le h_step_569
  have aux_sym_10106 := mul_le_mul_of_nonneg_left h_step_32919 h_step_17601
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) h_step_25833], by linarith⟩

theorem aux_le_lem_9662 {x Z : ℝ} (hx : 0 ≤ x) (aux_sym_5944 : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem aux_le_lem_4749 {β aux_sym_998 aux_sym_924 k Or X U w : ℝ} (hβ : 0 < β) (h_step_5902 : β ≤ aux_sym_998) (h_step_2853 : 1 ≤ aux_sym_924) (hk : 0 ≤ k)
    (hU : 0 < U) (h_step_31734 : w ^ 8 = U) (h_step_54353 : 0 ≤ X) (h_step_45997 : X ≤ β * aux_sym_924 * U)
    (hOr : Or = k * aux_sym_998 * X) :
    0 ≤ Or / (k * aux_sym_998) ∧ Or / (k * aux_sym_998) ≤ β * aux_sym_924 * U ∧
      0 ≤ β * Or / (k * aux_sym_998 ^ 2) ∧ β * Or / (k * aux_sym_998 ^ 2) ≤ β * aux_sym_924 * U ∧
      0 ≤ √(2 * Or / k) / aux_sym_998 ∧ √(2 * Or / k) / aux_sym_998 ≤ 2 * aux_sym_924 * w ^ 4 := by
  have h_step_47831 : 0 < aux_sym_998 := by linarith
  have h_step_17601 : 0 < aux_sym_924 := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have aux_sym_6142 : k ≠ 0 := hkp.ne'
    have h_step_15998 : aux_sym_998 ≠ 0 := h_step_47831.ne'
    have aux_sym_1323 : Or / (k * aux_sym_998) = X := by rw [hOr]; field_simp
    have aux_sym_1492 : β * Or / (k * aux_sym_998 ^ 2) = β * X / aux_sym_998 := by rw [hOr]; field_simp
    have aux_sym_4257 : 2 * Or / k = 2 * aux_sym_998 * X := by rw [hOr]; field_simp
    rw [aux_sym_1323, aux_sym_1492, aux_sym_4257]
    refine ⟨h_step_54353, h_step_45997, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ h_step_47831]
      have h1 := mul_le_mul_of_nonneg_left h_step_5902 h_step_54353
      have h2 := mul_le_mul_of_nonneg_right h_step_45997 h_step_47831.le
      linarith
    · rw [div_le_iff₀ h_step_47831, Real.sqrt_le_left (by positivity)]
      have e : (2 * aux_sym_924 * w ^ 4 * aux_sym_998) ^ 2 = 4 * aux_sym_924 ^ 2 * aux_sym_998 ^ 2 * U := by rw [← h_step_31734]; ring
      rw [e]
      have h1 : β * aux_sym_924 * U ≤ aux_sym_998 * aux_sym_924 * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_5902 h_step_17601.le) hU.le
      have h2 : aux_sym_924 ≤ aux_sym_924 ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ aux_sym_998 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (h_step_45997.trans h1) (by positivity : (0 : ℝ) ≤ 2 * aux_sym_998)
      have h5 : 0 ≤ aux_sym_998 ^ 2 * U * aux_sym_924 ^ 2 := by positivity
      linarith

theorem aux_le_lem_4469 {β aux_sym_924 s aux_sym_10320 w t aux_sym_5800 h_step_40008 lo ny h_step_46425 h_step_9067 ε aux_sym_6754 aux_sym_10151 aux_sym_9243 : ℝ}
    (hβ : 0 < β) (h_step_2853 : 1 ≤ aux_sym_924) (hs0 : 0 < s) (hθ₀ : 0 ≤ aux_sym_10320) (aux_sym_8118 : aux_sym_10320 + s < 1)
    (hw0 : 0 ≤ w) (huw : aux_sym_10320 + s ≤ w ^ 4) (h_step_18870 : w ^ 4 ≤ w ^ 2) (aux_sym_5848 : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (h_step_45913 : β ≤ 2 * aux_sym_924 * ε) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ β * aux_sym_924)
    (hPb : aux_sym_5800 ≤ aux_sym_924 ^ 3) (h_step_25160 : h_step_40008 ≤ aux_sym_924 ^ 3)
    (hlo : h_step_40008 * lo ≤ β * aux_sym_924) (h_step_4695 : 0 ≤ ny) (hny : ny ≤ aux_sym_924) (h_step_33108 : 0 ≤ h_step_46425) (h_step_27243 : h_step_46425 ≤ aux_sym_924)
    (h_step_36423 : h_step_9067 ≤ 2 * aux_sym_924) (h_step_2387 : 0 ≤ aux_sym_6754) (h_step_22010 : aux_sym_6754 ≤ β * aux_sym_924 * (aux_sym_10320 + s))
    (h_step_16003 : aux_sym_10151 ≤ β * aux_sym_924 * (aux_sym_10320 + s)) (h_step_52859 : 0 ≤ aux_sym_9243) (h_step_10263 : aux_sym_9243 ≤ 2 * aux_sym_924 * w ^ 4) :
    t * aux_sym_10320 + aux_sym_5800 * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * h_step_46425 + ε * ny) +
        h_step_9067 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (h_step_40008 * (lo * aux_sym_10320 + 20 * β * s ^ 20 + aux_sym_6754) + β * (ny + 1) * s ^ 8 + aux_sym_10151 +
            t * h_step_46425 * (4 * s ^ 9 + aux_sym_9243))) ≤
      ε * (100 * aux_sym_924 ^ 6 * w) := by
  have h_step_17601 : 0 < aux_sym_924 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have aux_sym_10045 : s ≤ aux_sym_10320 + s := by linarith
  have h_step_20508 : aux_sym_10320 ≤ aux_sym_10320 + s := by linarith
  have aux_sym_5406 : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ aux_sym_10320 + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans aux_sym_10045
  have aux_sym_5944 : ∀ m n : ℕ, m ≤ n → aux_sym_924 ^ m ≤ aux_sym_924 ^ n := fun m n h => pow_le_pow_right₀ h_step_2853 h
  have h_step_23455 : 0 ≤ β * (aux_sym_10320 + s) := by positivity
  have h_step_46199 : aux_sym_10320 + s ≤ w := huw.trans (h_step_18870.trans aux_sym_5848)
  have aux_sym_8407 : t * aux_sym_10320 ≤ 2 * aux_sym_924 ^ 2 * ε * (aux_sym_10320 + s) := by
    have a := mul_le_mul ht h_step_20508 hθ₀ (by positivity : 0 ≤ β * aux_sym_924)
    have b := mul_le_mul_of_nonneg_right h_step_45913 (by positivity : 0 ≤ aux_sym_924 * (aux_sym_10320 + s))
    linarith
  have h_step_51768 : 20 * β * s ^ 20 ≤ 20 * β * (aux_sym_10320 + s) :=
    mul_le_mul_of_nonneg_left (aux_sym_5406 20 (by norm_num)) (by positivity)
  have aux_sym_6691 : aux_sym_5800 * (20 * β * s ^ 20) ≤ 40 * aux_sym_924 ^ 4 * ε * (aux_sym_10320 + s) := by
    have b := mul_le_mul hPb h_step_51768 (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right h_step_45913 (by positivity : 0 ≤ 20 * aux_sym_924 ^ 3 * (aux_sym_10320 + s))
    linarith
  have h_step_11807 : t * h_step_46425 ≤ 2 * aux_sym_924 ^ 3 * ε := by
    have a := mul_le_mul ht h_step_27243 h_step_33108 (by positivity)
    have b := mul_le_mul_of_nonneg_right h_step_45913 (by positivity : 0 ≤ aux_sym_924 * aux_sym_924)
    linarith
  have aux_sym_5404 : 4 * s ^ 9 * (t * h_step_46425 + ε * ny) ≤ 12 * aux_sym_924 ^ 3 * ε * (aux_sym_10320 + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (aux_sym_5944 1 3 (by norm_num)) hε0.le
    have e : t * h_step_46425 + ε * ny ≤ 3 * aux_sym_924 ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (aux_sym_10320 + s) by linarith [aux_sym_5406 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have aux_sym_9350 : h_step_40008 * (lo * aux_sym_10320 + 20 * β * s ^ 20 + aux_sym_6754) + β * (ny + 1) * s ^ 8 + aux_sym_10151 ≤
      50 * aux_sym_924 ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo h_step_20508 hθ₀ (by positivity : 0 ≤ β * aux_sym_924)
    have a2 := mul_le_mul h_step_25160 h_step_51768 (by positivity) (by positivity)
    have a3 := mul_le_mul h_step_25160 h_step_22010 h_step_2387 (by positivity)
    have aux_sym_6438 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ aux_sym_924 + 1) hβ.le)
      (aux_sym_5406 8 (by norm_num)) (by positivity) (by positivity)
    have aux_sym_7014 := mul_le_mul_of_nonneg_right (aux_sym_5944 1 4 (by norm_num)) h_step_23455
    have aux_sym_2634 := mul_le_mul_of_nonneg_right (aux_sym_5944 3 4 (by norm_num)) h_step_23455
    have z0 := mul_le_mul_of_nonneg_right (aux_sym_5944 0 4 (by norm_num)) h_step_23455
    have h_step_24191 : h_step_40008 * (lo * aux_sym_10320 + 20 * β * s ^ 20 + aux_sym_6754) + β * (ny + 1) * s ^ 8 + aux_sym_10151 ≤
        25 * aux_sym_924 ^ 4 * (β * (aux_sym_10320 + s)) := by simp only [pow_zero, pow_one] at z0 aux_sym_7014; linarith
    have c := mul_le_mul_of_nonneg_right h_step_45913 (by positivity : 0 ≤ 25 * aux_sym_924 ^ 4 * (aux_sym_10320 + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * aux_sym_924 ^ 5 * ε)
    linarith
  have aux_sym_1252 : t * h_step_46425 * (4 * s ^ 9 + aux_sym_9243) ≤ 12 * aux_sym_924 ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + aux_sym_9243 ≤ 6 * aux_sym_924 * w ^ 4 := by
      have := aux_sym_5406 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right h_step_2853 (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul h_step_11807 a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * aux_sym_924 * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ aux_sym_924 + 1) (aux_sym_5406 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right h_step_2853 (by positivity : 0 ≤ aux_sym_10320 + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * aux_sym_924)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_step_40008 * (lo * aux_sym_10320 + 20 * β * s ^ 20 + aux_sym_6754) + β * (ny + 1) * s ^ 8 + aux_sym_10151 +
        t * h_step_46425 * (4 * s ^ 9 + aux_sym_9243)) ≤ (12 * aux_sym_924 ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add aux_sym_9350 aux_sym_1252) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have aux_sym_7014 := mul_le_mul_of_nonneg_right (aux_sym_5944 1 6 (by norm_num)) p
    have aux_sym_6603 := mul_le_mul_of_nonneg_right (aux_sym_5944 4 6 (by norm_num)) p
    have h_step_14060 := mul_le_mul_of_nonneg_right (aux_sym_5944 5 6 (by norm_num)) p
    have h_step_36088 : 0 ≤ aux_sym_924 ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at aux_sym_7014
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_step_40008 * (lo * aux_sym_10320 + 20 * β * s ^ 20 + aux_sym_6754) + β * (ny + 1) * s ^ 8 + aux_sym_10151 +
        t * h_step_46425 * (4 * s ^ 9 + aux_sym_9243))) ≤ 12 * aux_sym_924 ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have aux_sym_9087 := mul_le_mul h_step_36423 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (aux_sym_10320 + s) ≤ ε * w := mul_le_mul_of_nonneg_left h_step_46199 hε0.le
  have aux_sym_1492 : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left aux_sym_5848 hε0.le
  have p2 : 0 ≤ ε * (aux_sym_10320 + s) := by positivity
  have aux_sym_838 : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (aux_sym_5944 2 6 (by norm_num)) q p2 (by positivity)
  have aux_sym_10146 := mul_le_mul (aux_sym_5944 3 6 (by norm_num)) q p2 (by positivity)
  have aux_sym_10046 := mul_le_mul (aux_sym_5944 4 6 (by norm_num)) q p2 (by positivity)
  have aux_sym_4544 := mul_le_mul (aux_sym_5944 4 6 (by norm_num)) aux_sym_1492 aux_sym_838 (by positivity)
  have aux_sym_8279 : 0 ≤ aux_sym_924 ^ 6 * (ε * w) := by positivity
  linarith

end aux_sym_10207.AuxNs316.AuxNs4444
