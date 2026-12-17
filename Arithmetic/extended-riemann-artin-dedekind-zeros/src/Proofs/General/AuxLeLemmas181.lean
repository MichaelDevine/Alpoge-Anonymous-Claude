module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3841

theorem aux_le_lem_4146 {T β aux_sym_998 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_step_5902 : β ≤ aux_sym_998) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * aux_sym_998 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / aux_sym_998 ≤
      9 * T ^ (-3 : ℤ) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_37854 : 0 < aux_sym_998 := by linarith
  have h_step_45916 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr aux_sym_4786
  have h_step_4636 : T * y = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_1340 : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have aux_sym_8291 : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have aux_sym_7858 : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [aux_sym_1340, aux_sym_8291, aux_sym_7858]
  have hss : √T * √T = T := Real.mul_self_sqrt aux_sym_4786.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h_step_22521 : √T * y * √T = 1 := by rw [mul_right_comm, hss, h_step_4636]
  have h_step_6987 : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs h_step_6987
    linarith
  have aux_sym_7472 : 2 * (k * aux_sym_998 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * aux_sym_998 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [aux_sym_7472, h_step_4636, one_pow, one_mul]
  have h_step_47912 : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * aux_sym_998 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * aux_sym_998 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * aux_sym_998 * β * (4 * y ^ 6) ≤ (3 * aux_sym_998 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h_step_37854.le h_step_47912.le) (sub_nonneg.2 h_step_5902),
      mul_nonneg (mul_nonneg h_step_37854.le h_step_47912.le) h_step_45916]
  have h4 : √(2 * aux_sym_998 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * aux_sym_998 * y ^ 3 := by
    calc _ ≤ √((3 * aux_sym_998 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * aux_sym_998 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * aux_sym_998 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / aux_sym_998 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ h_step_37854]; linarith
  have aux_sym_10106 : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem aux_le_lem_6246 {aux_sym_7788 T β ε t nz aux_sym_6063 h_step_9067 o₂ aux_sym_3172 h_step_33120 Q h_step_13047 o₁ g : ℝ} (hT : 100 ≤ aux_sym_7788) (h_step_23329 : T = aux_sym_7788 ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * aux_sym_7788) ≤ ε) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ β * aux_sym_7788 ^ 3) (h_step_18726 : 0 ≤ nz) (hz : nz ≤ β * aux_sym_7788 ^ 4)
    (h_step_6692 : 0 ≤ aux_sym_6063) (hΦ : aux_sym_6063 ≤ aux_sym_7788 ^ 3) (h_step_2164 : 0 ≤ h_step_9067) (hω : h_step_9067 ≤ 2 * aux_sym_7788 ^ 3) (h_step_55078 : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (h_step_25036 : 0 ≤ aux_sym_3172) (h_step_33009 : aux_sym_3172 ≤ aux_sym_7788 ^ (-145 : ℤ)) (h_step_17208 : 0 ≤ Q) (hQ : Q ≤ 3 * aux_sym_7788 ^ 3)
    (h_step_17229 : 0 ≤ h_step_33120) (hl : h_step_33120 ≤ 3 * β * aux_sym_7788 ^ 3) (h_step_50586 : h_step_13047 = 20 * β * T ^ (-20 : ℤ)) (h_step_44402 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (aux_sym_6063 + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ h_step_33120 * aux_sym_3172 + Q * (20 * β * T ^ (-20 : ℤ)) + β * (aux_sym_6063 + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * aux_sym_3172 - -h_step_13047 + o₂ * (nz + ε * aux_sym_6063) + h_step_9067 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * aux_sym_7788 ^ (-31 : ℤ) := by
  subst h_step_23329 h_step_50586
  have aux_sym_4786 : 0 < aux_sym_7788 := by linarith
  have h_step_45916 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have h_step_45913 : β ≤ ε * (2 * aux_sym_7788) := (div_le_iff₀ (by positivity)).mp hε
  set x := aux_sym_7788⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr aux_sym_4786
  have h_step_17829 : aux_sym_7788 * x = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_55359 : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have h_step_18917 : ∀ n : ℕ, 0 ≤ aux_sym_7788 ^ n := fun n => pow_nonneg aux_sym_4786.le n
  have red : ∀ k m : ℕ, aux_sym_7788 ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, h_step_17829, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le h_step_55359 (Nat.succ_ne_zero m)).trans hx1
  have h_step_7163 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have aux_sym_7858 : (aux_sym_7788 ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have aux_sym_8291 : (aux_sym_7788 ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have aux_sym_1340 : (aux_sym_7788 ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have aux_sym_7247 : (aux_sym_7788 ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have h_step_47104 : aux_sym_7788 ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have h_step_32287 : aux_sym_7788 ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [aux_sym_7858] at ho₂
  rw [aux_sym_8291] at ho₁
  rw [aux_sym_8291, aux_sym_1340, aux_sym_7247] at hg
  rw [h_step_47104] at h_step_33009
  rw [aux_sym_7247, h_step_32287]
  have aux_sym_9572 : 1 ≤ aux_sym_7788 ^ 3 := one_le_pow₀ (by linarith)
  have h_step_7447 : aux_sym_6063 + 1 ≤ 2 * aux_sym_7788 ^ 3 := by linarith
  have hA : t * aux_sym_3172 ≤ 2 * ε * x ^ 141 :=
    calc t * aux_sym_3172 ≤ (β * aux_sym_7788 ^ 3) * x ^ 145 := mul_le_mul ht h_step_33009 h_step_25036 (mul_nonneg h_step_45916 (h_step_18917 3))
      _ ≤ (ε * (2 * aux_sym_7788) * aux_sym_7788 ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_45913 (h_step_18917 3)) (hxp 145)
      _ = 2 * ε * (aux_sym_7788 ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * aux_sym_7788)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (aux_sym_7788 ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * aux_sym_7788) * aux_sym_7788 ^ 4 := hz.trans (mul_le_mul_of_nonneg_right h_step_45913 (h_step_18917 4))
  have h_step_25767 : ε * aux_sym_6063 ≤ ε * aux_sym_7788 ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * aux_sym_6063) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * aux_sym_6063) ≤ (9 * x ^ 90) * (ε * (2 * aux_sym_7788) * aux_sym_7788 ^ 4 + ε * aux_sym_7788 ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg h_step_18726 (mul_nonneg hε0.le h_step_6692))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (aux_sym_7788 ^ 5 * x ^ (5 + 85)) + 9 * ε * (aux_sym_7788 ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : h_step_33120 * aux_sym_3172 ≤ 3 * β * x ^ 142 :=
    calc h_step_33120 * aux_sym_3172 ≤ (3 * β * aux_sym_7788 ^ 3) * x ^ 145 :=
        mul_le_mul hl h_step_33009 h_step_25036 (mul_nonneg (mul_nonneg (by norm_num) h_step_45916) (h_step_18917 3))
      _ = 3 * β * (aux_sym_7788 ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * aux_sym_7788 ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) h_step_45916) (hxp 600))
      _ = 60 * β * (aux_sym_7788 ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have aux_sym_8244 : β * (aux_sym_6063 + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (aux_sym_6063 + 1) * x ^ 240 ≤ β * (2 * aux_sym_7788 ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_7447 h_step_45916) (hxp 240)
      _ = 2 * β * (aux_sym_7788 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have aux_sym_10718 : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * aux_sym_7788 ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (aux_sym_7788 ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := h_step_7163 142 454
  have s2 := h_step_7163 142 94
  have aux_sym_7098 := h_step_7163 142 123
  simp only [Nat.reduceAdd] at s1 s2 aux_sym_7098
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have aux_sym_5336 := mul_le_mul_of_nonneg_left s1 h_step_45916
    have aux_sym_5555 := mul_le_mul_of_nonneg_left s2 h_step_45916
    have aux_sym_3657 := mul_le_mul_of_nonneg_left aux_sym_7098 h_step_45916
    linarith
  have h_step_32562 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (aux_sym_6063 + 1) * x ^ 240 ≤ (2 * aux_sym_7788 ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right h_step_7447 (hxp 240)
      _ = 2 * (aux_sym_7788 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have h_step_30553 : aux_sym_7788 * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have aux_sym_1323 : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left h_step_32562 (sq_nonneg ε)
  have aux_sym_1492 : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have aux_sym_4257 : ε * (β * x ^ 142) ≤ ε * (ε * (2 * aux_sym_7788) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_45913 (hxp 142)) hε0.le
  have aux_sym_9620 : ε * (ε * (2 * aux_sym_7788) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← h_step_30553]; ring
  have aux_sym_9858 := h_step_7163 140 96
  have aux_sym_4813 := h_step_7163 140 0
  simp only [Nat.reduceAdd] at aux_sym_9858 aux_sym_4813
  have aux_sym_4065 := mul_le_mul_of_nonneg_left aux_sym_9858 (sq_nonneg ε)
  have aux_sym_3922 := mul_le_mul_of_nonneg_left aux_sym_4813 (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have h_step_35026 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have aux_sym_7472 : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, h_step_35026]
  have h_step_54948 : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt aux_sym_7472
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : h_step_9067 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc h_step_9067 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * aux_sym_7788 ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω h_step_54948 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_step_18917 3))
      _ = 10 * ε * (aux_sym_7788 ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (h_step_7163 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (h_step_7163 31 567) hε0.le
  have aux_sym_2616 := mul_le_mul_of_nonneg_left (h_step_7163 31 53) hε0.le
  have aux_sym_9157 := mul_le_mul_of_nonneg_left (h_step_7163 31 55) hε0.le
  have aux_sym_3991 := mul_le_mul_of_nonneg_left (h_step_7163 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991
  have h_step_22103 : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3841
