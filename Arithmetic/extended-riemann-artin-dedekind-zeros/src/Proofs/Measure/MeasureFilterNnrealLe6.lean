module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs28

open aux_sym_9833

theorem aux_le_lem_7237 (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : AuxStruct286) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * aux_sym_7357.aux_decl_302 sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ aux_sym_7357.aux_decl_302 sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        aux_sym_7357.aux_decl_302 sc 5 + x * (4 * (20 * aux_sym_7357.aux_decl_302 sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ h_step_41210 => ?_⟩
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_41210
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg aux_sym_4786.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
  have h_step_26975 : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← aux_sym_5406]; norm_num
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = (y ^ 3)⁻¹ := by
    rw [← aux_sym_5406]; unfold aux_sym_7357.aux_decl_302; norm_num
  have aux_sym_8197 : aux_sym_7357.aux_decl_302 sc 6 = (y ^ 1)⁻¹ := by
    rw [← aux_sym_5406]; unfold aux_sym_7357.aux_decl_302; norm_num
  have h_step_49800 : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) h_step_41210 (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le h_step_36657
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ h_step_36657
  have h_step_26633 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have h_step_8675 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact h_step_49800
  have aux_sym_8179 : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have h_step_5525 : Θ ^ C ≤ y := by nlinarith
  have h_step_43846 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have h_step_424 : 100 ≤ y := by nlinarith
  have h_step_47912 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_5295 : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have h_step_35297 : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have h_step_26524 : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have h_step_40069 : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [aux_sym_6595, aux_sym_8197, h_step_26975, a3, a1]
    have h_step_50940 : 0 ≤ y ^ 7 := by positivity
    have aux_sym_5336 : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right aux_sym_5336 hz
  · intro x hx0 hx
    rw [aux_sym_6595, aux_sym_8197, h_step_26975, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) h_step_35297 (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end aux_sym_10207.Filter.MeasureFilterNs28
