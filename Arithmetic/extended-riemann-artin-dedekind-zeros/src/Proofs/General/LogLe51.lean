module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.LogNs18


theorem aux_le_lem_703 {aux_sym_7788 T β Q : ℝ} (hT : 100 ≤ aux_sym_7788) (h_step_23329 : T = aux_sym_7788 ^ 30) (hβ : 0 < β) (h_step_17208 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * aux_sym_7788 ^ (-140 : ℤ) := by
  have aux_sym_9449 : 0 < aux_sym_7788 := by linarith
  have h1 : (1 : ℝ) ≤ aux_sym_7788 := by linarith
  have e1 : T ^ (-20 : ℤ) = (aux_sym_7788 ^ 600)⁻¹ := by
    rw [h_step_23329, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : aux_sym_7788 ^ (-140 : ℤ) = (aux_sym_7788 ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ aux_sym_7788 ^ 30 := h_step_23329 ▸ hQ
  have h_step_34892 : (100 : ℝ) ≤ aux_sym_7788 ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * aux_sym_7788 ^ 140 ≤ aux_sym_7788 ^ 600 := by
    have hs : aux_sym_7788 ^ 600 = aux_sym_7788 ^ 30 * aux_sym_7788 ^ 140 * aux_sym_7788 ^ 430 := by ring
    have hp : 0 < aux_sym_7788 ^ 140 := by positivity
    have hp2 : 0 < aux_sym_7788 ^ 30 * aux_sym_7788 ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (aux_sym_7788 ^ 600)⁻¹) = β * (20 * Q / aux_sym_7788 ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem aux_le_lem_1993 {aux_sym_7788 T x : ℝ} (hT : 100 ≤ aux_sym_7788) (h_step_23329 : T = aux_sym_7788 ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ aux_sym_7788 ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ aux_sym_7788 ^ (-200 : ℤ) := by
  have aux_sym_9449 : 0 < aux_sym_7788 := by linarith
  have h1 : (1 : ℝ) ≤ aux_sym_7788 := by linarith
  have e1 : T ^ (-8 : ℤ) = (aux_sym_7788 ^ 240)⁻¹ := by
    rw [h_step_23329, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : aux_sym_7788 ^ (-200 : ℤ) = (aux_sym_7788 ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ aux_sym_7788 ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ aux_sym_7788 ^ 3 := by
    have aux_sym_10106 : aux_sym_7788 ^ 6 = (aux_sym_7788 ^ 3) ^ 2 := by ring
    nlinarith
  have h_step_34892 : (100 : ℝ) ≤ aux_sym_7788 ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * aux_sym_7788 ^ 200 ≤ aux_sym_7788 ^ 240 := by
    have hs : aux_sym_7788 ^ 240 = aux_sym_7788 ^ 3 * aux_sym_7788 ^ 200 * aux_sym_7788 ^ 37 := by ring
    have hp : 0 < aux_sym_7788 ^ 200 := by positivity
    have hp2 : 0 < aux_sym_7788 ^ 3 * aux_sym_7788 ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem aux_le_lem_544 {aux_sym_7788 T β aux_sym_2277 x : ℝ} (hT : 100 ≤ aux_sym_7788) (h_step_23329 : T = aux_sym_7788 ^ 30) (hβ : 0 < β) (h_step_45186 : 0 ≤ aux_sym_2277)
    (h_step_46242 : aux_sym_2277 ≤ β * aux_sym_7788 ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ aux_sym_7788 ^ 6) :
    aux_sym_7788 ^ (-40 : ℤ) * aux_sym_2277 * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * aux_sym_7788 ^ (-140 : ℤ) := by
  have aux_sym_9449 : 0 < aux_sym_7788 := by linarith
  have h1 : (1 : ℝ) ≤ aux_sym_7788 := by linarith
  have hn := aux_le_lem_1993 hT h_step_23329 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [h_step_23329]; positivity
    positivity
  have h_step_55551 : aux_sym_7788 ^ (-40 : ℤ) = (aux_sym_7788 ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have h_step_50442 : aux_sym_7788 ^ (-200 : ℤ) = (aux_sym_7788 ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have h_step_26652 : aux_sym_7788 ^ (-140 : ℤ) = (aux_sym_7788 ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [h_step_50442] at hn
  rw [h_step_55551, h_step_26652]
  calc (aux_sym_7788 ^ 40)⁻¹ * aux_sym_2277 * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (aux_sym_7788 ^ 40)⁻¹ * (β * aux_sym_7788 ^ 2) * (aux_sym_7788 ^ 200)⁻¹ := by gcongr
    _ = β * (aux_sym_7788 ^ 238)⁻¹ := by field_simp
    _ ≤ β * (aux_sym_7788 ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_le_lem_355 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_step_504 : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) h_step_504
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos aux_sym_4786
    _ ≤ T ^ 2 := by nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.LogNs18
