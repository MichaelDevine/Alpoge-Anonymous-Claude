import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

private lemma aux_eq_lem_3344 (x : ℝ) (hx : 2 ≤ x) :
    auxDef_2695 x = fun t => max 0 (min ((x - 2) * (t - 1)) (x - t)) := by
  funext t
  unfold auxDef_2695
  split_ifs with h1 h2 h3
  · rw [max_eq_left (min_le_of_left_le (show (x - 2) * (t - 1) ≤ 0 by nlinarith))]
  · simp only [not_le] at h1
    rw [min_eq_left (show (x - 2) * (t - 1) ≤ x - t by nlinarith),
      max_eq_right (show (0 : ℝ) ≤ (x - 2) * (t - 1) by nlinarith)]
  · simp only [not_le] at h1 h2
    rw [min_eq_right (show x - t ≤ (x - 2) * (t - 1) by nlinarith),
      max_eq_right (show (0 : ℝ) ≤ x - t by linarith)]
  · simp only [not_le] at h1 h2 h3
    rw [max_eq_left (min_le_of_right_le (show x - t ≤ 0 by linarith))]

theorem continuous_lem_153 (x : ℝ) (hx : 2 ≤ x) : Continuous (auxDef_2695 x) := by
  rw [aux_eq_lem_3344 x hx]
  exact continuous_const.max ((continuous_const.mul (continuous_id.sub continuous_const)).min
    (continuous_const.sub continuous_id))

theorem aux_eq_lem_7782 (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : auxDef_2695 x n = x - n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold auxDef_2695
  simp only [show ¬ ((n : ℝ) ≤ 1) by linarith, ↓reduceIte]
  split_ifs with h
  · have : (n : ℝ) = 2 := le_antisymm h h2
    rw [this]; ring
  · rfl

private lemma aux_lem_20852 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) ∉ Set.uIcc a b := by
  intro h
  rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]

private lemma complex_eq_lem_208 (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * t := by
  have aux_sym_9449 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have := cpow_add (s - 1) 1 aux_sym_9449
  rw [cpow_one, sub_add_cancel] at this
  exact this

theorem complex_eq_lem_291 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    integralComplexDef_3 x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  have h_step_48525 : s + 1 ≠ 0 := by
    intro h; apply h₁; linear_combination h
  have hs1 : s - 1 ≠ -1 := by
    intro h; apply h₀; linear_combination h
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have h_step_37944 := continuous_lem_153 x hx
  have hint : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun t : ℝ => ((auxDef_2695 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) volume a b := by
    intro a b ha hb
    exact (intervalIntegral.intervalIntegrable_cpow (Or.inr (aux_lem_20852 a b ha hb))).continuousOn_mul
      (continuous_ofReal.comp h_step_37944).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 2 one_pos two_pos)
    (hint 2 x two_pos (by linarith))
  have e1 : (∫ t in (1 : ℝ)..2, ((auxDef_2695 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in (1 : ℝ)..2, ((x : ℂ) - 2) * (t : ℂ) ^ s - ((x : ℂ) - 2) * (t : ℂ) ^ (s - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have htp : 0 < t := by linarith [ht.1]
    have hw : auxDef_2695 x t = (x - 2) * (t - 1) := by
      unfold auxDef_2695
      split_ifs with h1 h2
      · have : t = 1 := le_antisymm h1 ht.1
        rw [this]; ring
      · rfl
      all_goals exact absurd ht.2 h2
    simp only
    rw [hw, complex_eq_lem_208 t htp s]
    push_cast; ring
  have e2 : (∫ t in (2 : ℝ)..x, ((auxDef_2695 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in (2 : ℝ)..x, (x : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htp : 0 < t := by linarith [ht.1]
    have hw : auxDef_2695 x t = x - t := by
      unfold auxDef_2695
      simp only [show ¬ (t ≤ 1) by linarith [ht.1], ↓reduceIte]
      split_ifs with h2 h3
      · have : t = 2 := le_antisymm h2 ht.1
        rw [this]; ring
      · rfl
      · exact absurd ht.2 h3
    simp only
    rw [hw, complex_eq_lem_208 t htp s]
    push_cast; ring
  have h_step_46777 := aux_lem_20852 1 2 one_pos two_pos
  have h_step_16505 := aux_lem_20852 2 x two_pos (by linarith)
  have hI1 : (∫ t in (1 : ℝ)..2, ((x : ℂ) - 2) * (t : ℂ) ^ s - ((x : ℂ) - 2) * (t : ℂ) ^ (s - 1)) =
      ((x : ℂ) - 2) * (((2 : ℂ) ^ (s + 1) - 1) / (s + 1) - ((2 : ℂ) ^ s - 1) / s) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cpow (Or.inr ⟨h₁, h_step_46777⟩),
      integral_cpow (Or.inr ⟨hs1, h_step_46777⟩)]
    · simp only [sub_add_cancel, ofReal_one, one_cpow]
      push_cast; ring
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h_step_46777)).const_mul _
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h_step_46777)).const_mul _
  have hI2 : (∫ t in (2 : ℝ)..x, (x : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s) =
      (x : ℂ) * (((x : ℂ) ^ s - (2 : ℂ) ^ s) / s) - ((x : ℂ) ^ (s + 1) - (2 : ℂ) ^ (s + 1)) / (s + 1) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      integral_cpow (Or.inr ⟨hs1, h_step_16505⟩), integral_cpow (Or.inr ⟨h₁, h_step_16505⟩)]
    · simp only [sub_add_cancel]
      push_cast; ring
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h_step_16505)).const_mul _
    · exact intervalIntegral.intervalIntegrable_cpow (Or.inr h_step_16505)
  have h2s : (2 : ℂ) ^ (s + 1) = 2 * (2 : ℂ) ^ s := by
    rw [cpow_add _ _ two_ne_zero, cpow_one]; ring
  have hxs : (x : ℂ) ^ (s + 1) = x * (x : ℂ) ^ s := by
    rw [cpow_add _ _ hx0, cpow_one]; ring
  unfold integralComplexDef_3
  rw [← hsplit, e1, e2, hI1, hI2, h2s, hxs]
  field_simp
  ring

end AuxNs147
end Core
end AuxNs288
