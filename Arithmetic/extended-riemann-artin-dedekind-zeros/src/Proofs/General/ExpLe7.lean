module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Proofs.General.ExpLe8

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs316.AuxNs4444

theorem le_of_exp_lem_16 {β aux_sym_998 aux_sym_924 T aux_sym_10320 η t aux_sym_5800 h_step_40008 lo hi k Or ny h_step_46425 h_step_9067 ε aux_sym_9350 : ℝ}
    (hβ : 0 < β) (h_step_5902 : β ≤ aux_sym_998) (h_step_2853 : 1 ≤ aux_sym_924) (hT : 100 ≤ T) (hθ₀ : 0 ≤ aux_sym_10320) (hX : aux_sym_10320 + T⁻¹ < 1)
    (h_step_25833 : 0 < η) (hη : η ≤ 1 / 50) (h_step_569 : η⁻¹ ≤ aux_sym_924)
    (aux_sym_9449 : 0 ≤ t) (ht : t ≤ β * aux_sym_924) (h_step_43540 : 0 ≤ aux_sym_5800) (hPb : aux_sym_5800 ≤ aux_sym_924 ^ 3) (h_step_16441 : 0 ≤ h_step_40008) (h_step_25160 : h_step_40008 ≤ aux_sym_924 ^ 3)
    (h_step_54627 : 0 ≤ lo) (hlo : h_step_40008 * lo ≤ β * aux_sym_924) (h_step_5248 : 0 ≤ hi) (hhi : hi ≤ β * aux_sym_924) (hk : 0 ≤ k)
    (hOr : Or = k * aux_sym_998 * (hi * aux_sym_10320 + β * T ^ 2 * T ^ (-8 : ℤ)))
    (h_step_4695 : 0 ≤ ny) (hny : ny ^ 2 ≤ aux_sym_924) (h_step_33108 : 0 ≤ h_step_46425) (h_step_27243 : h_step_46425 ^ 2 ≤ aux_sym_924) (h_step_42438 : 0 ≤ h_step_9067) (h_step_36423 : h_step_9067 ≤ 2 * aux_sym_924)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (h_step_41157 : aux_sym_9350 = h_step_40008 * (lo * aux_sym_10320 + 20 * β * T ^ (-20 : ℤ) + Or / (k * aux_sym_998)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * aux_sym_998 ^ 2)) :
    t * aux_sym_10320 + aux_sym_5800 * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * h_step_46425 + ε * ny) +
        h_step_9067 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (aux_sym_9350 + t * h_step_46425 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / aux_sym_998))) ≤
      ε * (100 * aux_sym_924 ^ 6 * (aux_sym_10320 + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have aux_sym_8291 : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have aux_sym_1340 : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have aux_sym_7247 : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have aux_sym_8197 : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [aux_sym_8291]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [aux_sym_8197] at hOr
  rw [aux_sym_8291, aux_sym_7247] at h_step_41157
  rw [aux_sym_8291, aux_sym_1340, aux_sym_7247]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr aux_sym_4786
  generalize T⁻¹ = s at hs0 hX hOr h_step_41157 ⊢
  have hu0 : 0 < aux_sym_10320 + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (aux_sym_10320 + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have h_step_31734 : w ^ 8 = aux_sym_10320 + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have aux_sym_5848 : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have h_step_18870 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : aux_sym_10320 + s ≤ w ^ 4 := by
    rw [← h_step_31734]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, h_step_53852⟩ := exp_le_lem_305 h_step_25833 hη h_step_569
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h_step_45913 : β ≤ 2 * aux_sym_924 * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right h_step_53852 hβ.le]
  have h_step_6342 : ny ≤ aux_sym_924 := aux_le_lem_9662 h_step_4695 h_step_2853 hny
  have h_step_18964 : h_step_46425 ≤ aux_sym_924 := aux_le_lem_9662 h_step_33108 h_step_2853 h_step_27243
  have h_step_45997 : hi * aux_sym_10320 + β * s ^ 6 ≤ β * aux_sym_924 * (aux_sym_10320 + s) := by
    have h1 : hi * aux_sym_10320 ≤ β * aux_sym_924 * aux_sym_10320 := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * aux_sym_924 := le_mul_of_one_le_right (by positivity) h_step_2853
    linarith
  obtain ⟨h_step_2387, h_step_22010, -, h_step_16003, h_step_52859, h_step_10263⟩ :=
    aux_le_lem_4749 hβ h_step_5902 h_step_2853 hk hu0 h_step_31734 (by positivity) h_step_45997 hOr
  subst h_step_41157
  exact aux_le_lem_4469 hβ h_step_2853 hs0 hθ₀ hX hw0.le huw h_step_18870 aux_sym_5848 hε0 h_step_45913 aux_sym_9449 ht hPb h_step_25160 hlo h_step_4695 h_step_6342
    h_step_33108 h_step_18964 h_step_36423 h_step_2387 h_step_22010 h_step_16003 h_step_52859 h_step_10263

end aux_sym_10207.AuxNs316.AuxNs4444
