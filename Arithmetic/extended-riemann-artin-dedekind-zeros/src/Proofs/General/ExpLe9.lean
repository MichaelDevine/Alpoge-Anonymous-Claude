module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

theorem aux_le_lem_9600 {aux_sym_5427 β aux_sym_2277 nN aux_sym_6170 : ℝ} (hT : 100 ≤ aux_sym_5427) (hβ : 1 ≤ β) (h_step_46242 : β ≤ aux_sym_2277) (aux_sym_6804 : 0 ≤ nN)
    (hN : nN ≤ aux_sym_5427 ^ 6) (h_step_23455 : 0 ≤ aux_sym_6170) (hU : aux_sym_6170 ≤ aux_sym_5427 ^ 6) :
    aux_sym_5427 ^ (-40 : ℤ) * (nN + aux_sym_6170) / 2 + 12 * (β * aux_sym_5427 ^ (-140 : ℤ)) / ((aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_2277) +
      2 * aux_sym_5427 ^ (-200 : ℤ) / aux_sym_5427 ^ (-40 : ℤ) ≤ aux_sym_5427 ^ (-31 : ℤ) := by
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have aux_sym_9572 : 1 ≤ aux_sym_5427 := by linarith
  have aux_sym_8036 : aux_sym_5427 ≠ 0 := aux_sym_4786.ne'
  have h_step_45186 : 0 < aux_sym_2277 := by linarith
  have hp : ∀ k : ℤ, 0 < aux_sym_5427 ^ k := fun k => zpow_pos aux_sym_4786 k
  have h1 : aux_sym_5427 ^ (-40 : ℤ) * (nN + aux_sym_6170) / 2 ≤ aux_sym_5427 ^ (-34 : ℤ) := by
    have aux_sym_10106 : aux_sym_5427 ^ (-40 : ℤ) * aux_sym_5427 ^ (6 : ℕ) = aux_sym_5427 ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ aux_sym_8036]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * aux_sym_5427 ^ (-140 : ℤ)) / ((aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_2277) ≤ 12 * aux_sym_5427 ^ (-60 : ℤ) := by
    have hsq : (aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_5427 ^ (-60 : ℤ) = aux_sym_5427 ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ aux_sym_8036]; norm_num
    have hq : 0 < (aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_5427 ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_2277 := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left h_step_46242 hq.le
    nlinarith
  have h3 : 2 * aux_sym_5427 ^ (-200 : ℤ) / aux_sym_5427 ^ (-40 : ℤ) = 2 * aux_sym_5427 ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ aux_sym_8036]; norm_num
  have h_step_14821 : aux_sym_5427 ^ (-60 : ℤ) ≤ aux_sym_5427 ^ (-34 : ℤ) := zpow_le_zpow_right₀ aux_sym_9572 (by norm_num)
  have h_step_51369 : aux_sym_5427 ^ (-160 : ℤ) ≤ aux_sym_5427 ^ (-34 : ℤ) := zpow_le_zpow_right₀ aux_sym_9572 (by norm_num)
  have h31 : aux_sym_5427 ^ (3 : ℕ) * aux_sym_5427 ^ (-34 : ℤ) = aux_sym_5427 ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ aux_sym_8036]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ aux_sym_5427 ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have h_step_8262 : (15 : ℝ) ≤ aux_sym_5427 ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right h_step_8262 (hp (-34)).le
  linarith

theorem exp_le_lem_10 {aux_sym_5427 η β : ℝ} (hT : 0 < aux_sym_5427) (hη : aux_sym_5427⁻¹ ≤ η) (h_step_21851 : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * aux_sym_5427) ≤ (1 - Real.exp (-η)) * β := by
  have h_step_25833 : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : aux_sym_5427⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * aux_sym_5427) = (aux_sym_5427⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem aux_le_lem_6927 {aux_sym_5427 : ℝ} (hT : 2 ≤ aux_sym_5427) : 2 * aux_sym_5427 ^ (-31 : ℤ) ≤ aux_sym_5427 ^ (-30 : ℤ) := by
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have h : aux_sym_5427 ^ (-30 : ℤ) = aux_sym_5427 ^ (-31 : ℤ) * aux_sym_5427 := by
    rw [← zpow_add_one₀ aux_sym_4786.ne']; norm_num
  have hp := zpow_pos aux_sym_4786 (-31 : ℤ)
  rw [h]; nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869
