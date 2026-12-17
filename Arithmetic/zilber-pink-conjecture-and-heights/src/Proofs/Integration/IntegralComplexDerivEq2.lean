import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8

namespace AuxNs288
namespace Core
namespace AuxNs4722

open Complex

theorem integral_log_eq_lem (x : ℝ) (hx : 2 ≤ x) :
    aux_sym_7591 x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hpos : ∀ t ∈ Set.uIcc (2:ℝ) x, 1 < t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (2:ℝ) x,
      HasDerivAt (fun t => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have h1 := hpos t ht
    have aux_sym_9449 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos h1).ne'
    have h := (hasDerivAt_id' t).div (Real.hasDerivAt_log aux_sym_9449) hl
    convert h using 1
    rw [mul_inv_cancel₀ aux_sym_9449]
    field_simp
  have h_step_3469 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    intro t ht
    have h1 := hpos t ht
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos h1).ne').continuousWithinAt
  have h_step_3693 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc 2 x) := by
    intro t ht
    have h1 := hpos t ht
    exact (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
      (pow_ne_zero 2 (Real.log_pos h1).ne')).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((h_step_3469.sub h_step_3693).intervalIntegrable)
  rw [intervalIntegral.integral_sub h_step_3469.intervalIntegrable h_step_3693.intervalIntegrable] at hint
  have h_step_26368 : aux_sym_7591 x = ∫ t in (2 : ℝ)..x, 1 / Real.log t := rfl
  rw [h_step_26368]
  linarith

private lemma continuous_lem_208 (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => 1 / √t) (Set.uIcc 2 x) := by
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
    (Real.sqrt_pos.2 (by linarith [ht.1])).ne').continuousWithinAt

theorem integral_le_lem_3 (x : ℝ) (hx : 2 ≤ x) : ∫ t in (2 : ℝ)..x, 1 / √t ≤ 2 * √x := by
  have hderiv : ∀ t ∈ Set.uIcc (2:ℝ) x, HasDerivAt (fun t => 2 * √t) (1 / √t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have aux_sym_9449 : t ≠ 0 := by linarith [ht.1]
    have hs : √t ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.1])).ne'
    convert (Real.hasDerivAt_sqrt aux_sym_9449).const_mul 2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_lem_208 x hx).intervalIntegrable]
  have := Real.sqrt_nonneg 2
  show 2 * √x - 2 * √2 ≤ 2 * √x
  linarith

theorem integral_log_le_lem_5 (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (√t * Real.log t) ≤ 2 * √x / Real.log 2 := by
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : ContinuousOn (fun t : ℝ => 1 / (√t * Real.log t)) (Set.uIcc 2 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have h1 : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div
      (Real.continuous_sqrt.continuousAt.mul (Real.continuousAt_log (by linarith)))
      (mul_ne_zero (Real.sqrt_pos.2 (by linarith)).ne' (Real.log_pos h1).ne')).continuousWithinAt
  have aux_sym_514 : ContinuousOn (fun t : ℝ => (1 / Real.log 2) * (1 / √t)) (Set.uIcc 2 x) :=
    continuousOn_const.mul (continuous_lem_208 x hx)
  have hmono : ∫ t in (2:ℝ)..x, 1 / (√t * Real.log t)
      ≤ ∫ t in (2:ℝ)..x, (1 / Real.log 2) * (1 / √t) := by
    apply intervalIntegral.integral_mono_on hx hc1.intervalIntegrable aux_sym_514.intervalIntegrable
    intro t ht
    have hs : 0 < √t := Real.sqrt_pos.2 (by linarith [ht.1])
    have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hmono
  have h2 := integral_le_lem_3 x hx
  calc _ ≤ _ := hmono
    _ ≤ (1 / Real.log 2) * (2 * √x) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * √x / Real.log 2 := by ring

end AuxNs4722
end Core
end AuxNs288
