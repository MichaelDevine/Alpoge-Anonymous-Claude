module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_sym_373 (sc : AuxStruct286) (hT : aux_sym_7357.auxDef_12108 sc) :
    2 * aux_sym_7357.aux_decl_302 sc 2 + Real.sqrt (2 * (2 * sc.T ^ (1 / 18 : ℝ) * aux_sym_7357.aux_decl_302 sc 1 +
      sc.T ^ (1 / 900 : ℝ) / (2 * sc.T ^ (1 / 18 : ℝ)) +
      2 * aux_sym_7357.aux_decl_302 sc 2 * (1 + sc.T ^ (1 / 18 : ℝ)) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) +
      2 * (2 * aux_sym_7357.aux_decl_302 sc 2) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  have ht : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9449 : 0 < sc.T := lt_of_lt_of_le (by positivity) ht
  have aux_sym_799 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) ht
  obtain ⟨s, hs⟩ : ∃ s, s = sc.T ^ (1 / 1800 : ℝ) := ⟨_, rfl⟩
  have hsk : ∀ k : ℕ, s ^ k = sc.T ^ ((k : ℝ) / 1800) := fun k => by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_9449.le]; congr 1; ring
  have h_step_13765 : 100 ≤ s := by
    have h1 : (100 : ℝ) ^ 1800 ≤ sc.T := by
      refine le_trans ?_ ht
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : ((100 : ℝ) ^ 1800) ^ (1 / 1800 : ℝ) = 100 := by
      rw [show (1 / 1800 : ℝ) = ((1800 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hs, ← h3]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hΛ : sc.T ^ (1 / 18 : ℝ) = s ^ 100 := by rw [hsk]; norm_num
  have hH : sc.T ^ (1 / 900 : ℝ) = s ^ 2 := by rw [hsk]; norm_num
  have h1 : aux_sym_7357.aux_decl_302 sc 1 = (s ^ 600)⁻¹ := by rw [hsk, aux_sym_7357.aux_decl_302, ← Real.rpow_neg aux_sym_9449.le]; norm_num
  have h2 : aux_sym_7357.aux_decl_302 sc 2 = (s ^ 200)⁻¹ := by rw [hsk, aux_sym_7357.aux_decl_302, ← Real.rpow_neg aux_sym_9449.le]; norm_num
  have h4 : (s ^ 25)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    rw [hsk, aux_sym_7357.aux_decl_302, ← Real.rpow_neg aux_sym_9449.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_799 (by norm_num)
  rw [hΛ, hH, h1, h2, Real.sqrt_sq hs0.le]
  refine le_trans ?_ h4
  obtain ⟨w, hw⟩ : ∃ w, w = s⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hs0
  have hw1 : w ≤ 1 / 100 := by rw [hw, one_div]; exact inv_anti₀ (by norm_num) h_step_13765
  have hI : 2 * (2 * s ^ 100 * (s ^ 600)⁻¹ + s ^ 2 / (2 * s ^ 100) + 2 * (s ^ 200)⁻¹ * (1 + s ^ 100) * s) +
      2 * (2 * (s ^ 200)⁻¹) * s = 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 := by
    rw [hw]; field_simp; ring
  rw [hI, show (s ^ 200)⁻¹ = w ^ 200 by rw [hw, inv_pow], show (s ^ 25)⁻¹ = w ^ 25 by rw [hw, inv_pow]]
  have p : ∀ k : ℕ, 61 ≤ k → w ^ k ≤ w ^ 61 := fun k hk => pow_le_pow_of_le_one hw0.le (by linarith) hk
  have h_step_38790 : 0 ≤ w ^ 30 := by positivity
  have h_step_24191 : 0 ≤ w ^ 25 := by positivity
  have h_step_14821 : 0 ≤ (w ^ 30) ^ 2 := by positivity
  have aux_sym_5952 : 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 ≤ (w ^ 30) ^ 2 := by
    have a1 := p 500 (by norm_num)
    have a2 := p 98 (by norm_num)
    have a3 := p 199 (by norm_num)
    have aux_sym_6438 := p 99 (by norm_num)
    have e : w ^ 61 = w * (w ^ 30) ^ 2 := by ring
    have m := mul_le_mul_of_nonneg_right hw1 h_step_14821
    have h_step_42616 : 0 ≤ w ^ 61 := by positivity
    linarith
  have hsq : Real.sqrt (4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99) ≤ w ^ 30 :=
    (Real.sqrt_le_sqrt aux_sym_5952).trans_eq (Real.sqrt_sq h_step_38790)
  have aux_sym_8407 : w ^ 200 ≤ w ^ 31 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have aux_sym_6691 : w ^ 30 ≤ w ^ 26 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have e1 : w ^ 31 = w * w ^ 30 := by ring
  have e2 : w ^ 26 = w * w ^ 25 := by ring
  have m1 := mul_le_mul_of_nonneg_right hw1 h_step_38790
  have aux_sym_1112 := mul_le_mul_of_nonneg_right hw1 h_step_24191
  linarith

end aux_sym_10207.Filter.MeasureFilterNs2
