import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Complex.ComplexLogSum
import Proofs.Measure.MeasurableMeasureIntegralEqZero8
import Proofs.Norm.ComplexNormLogLe4
import Proofs.Measure.MeasureIntegrableIntegral108
import Proofs.Norm.ComplexNorm3

namespace AuxNs288
namespace AuxNs1312

open Complex

private lemma log_lt_lem_10 : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp (11 / 10) ^ 10 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : (3 : ℝ) ^ 10 < Real.exp (11 / 10) ^ 10 := by
    rw [h2]
    calc (3 : ℝ) ^ 10 < 2.7182818283 ^ 11 := by norm_num
      _ < Real.exp 1 ^ 11 := by gcongr
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).1 h3

private lemma log_lt_lem_12 : 9 / 5 < Real.log (2 * Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h := Real.exp_one_lt_d9
  have hp := Real.pi_gt_d2
  have h2 : Real.exp (9 / 5) ^ 5 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (9 / 5) ^ 5 < (2 * Real.pi) ^ 5 := by
    rw [h2]
    calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
      _ < (2 * 3.14) ^ 5 := by norm_num
      _ < (2 * Real.pi) ^ 5 := by gcongr
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num)).1 h3

private lemma complex_eq_zero_of_deriv_lem_4 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (x ^ 2 + (ρ : ℂ).im ^ 2))) := by
  refine (complex_eq_zero_of_deriv_lem_5 F hF hG hz).of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
  · have : 0 < x ^ 2 + (ρ : ℂ).im ^ 2 := by nlinarith [sq_nonneg (ρ : ℂ).im]
    positivity
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply one_div_le_one_div_of_le (by nlinarith [sq_nonneg (ρ : ℂ).im])
    nlinarith

private lemma of_complex_deriv_lem_15 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (Y : ℝ) :
    AntitoneOn (fun α : ℝ => Core.complexSumDef_42 F (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2))) (Set.Icc 1 Y) := by
  intro x hx y hy hxy
  simp only [Core.complexSumDef_42]
  refine Summable.tsum_le_tsum (fun ρ => ?_) (complex_eq_zero_of_deriv_lem_4 F hF hG hz y hy.1)
    (complex_eq_zero_of_deriv_lem_4 F hF hG hz x hx.1)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply one_div_le_one_div_of_le (by nlinarith [sq_nonneg (ρ : ℂ).im, hx.1])
  nlinarith [hx.1]

private lemma aux_lem_30112 (Y : ℝ) :
    AntitoneOn (fun α : ℝ => sumDef_158 (1 / 2 + α) / α) (Set.Icc 1 Y) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1]
  have aux_sym_6589 : sumDef_158 (1 / 2 + y) ≤ sumDef_158 (1 / 2 + x) := by
    unfold sumDef_158
    refine Summable.tsum_le_tsum (fun n => ?_) (aux_lem_8425 _ (by linarith [hy.1]))
      (aux_lem_8425 _ (by linarith [hx.1]))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_pos_of_pos (by linarith) _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc sumDef_158 (1 / 2 + y) / y ≤ sumDef_158 (1 / 2 + x) / y := by
        apply div_le_div_of_nonneg_right aux_sym_6589; linarith
    _ ≤ sumDef_158 (1 / 2 + x) / x := div_le_div_of_nonneg_left (aux_le_lem_2304 _) hx0 hxy

private noncomputable def aux_decl_467 (l A M : ℝ) (x : ℝ) : ℝ :=
  l / 2 * Real.log x + 2 * M * (Real.log (x - 1 / 2) - Real.log (x + 1 / 2)) +
    A * (Real.log x ^ 2 / 4 - 3 / 4 * x⁻¹ - Real.log (2 * Real.pi) / 2 * Real.log x)

private noncomputable def logDef_132 (l A M : ℝ) (x : ℝ) : ℝ :=
  l / 2 * (1 / x) + M * (2 / (x - 1 / 2) - 2 / (x + 1 / 2)) +
    A * (Real.log x / (2 * x) + 3 / (4 * x ^ 2) - Real.log (2 * Real.pi) / (2 * x))

private lemma deriv_lem_33 (l A M x : ℝ) (hx : 1 / 2 < x) :
    HasDerivAt (aux_decl_467 l A M) (logDef_132 l A M x) x := by
  have h0 : x ≠ 0 := by intro h; linarith
  have h1 : x - 1 / 2 ≠ 0 := by intro h; linarith
  have h2 : x + 1 / 2 ≠ 0 := by intro h; linarith
  have hl := Real.hasDerivAt_log h0
  have aux_sym_2961 := ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).log h1
  have aux_sym_7560 := ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).log h2
  have hinv := hasDerivAt_inv h0
  have hA1 := ((hl.pow 2).div_const 4).sub (hinv.const_mul (3 / 4))
  have hA2 := (hA1.sub (hl.const_mul (Real.log (2 * Real.pi) / 2))).const_mul A
  have hB := (aux_sym_2961.sub aux_sym_7560).const_mul (2 * M)
  have := ((hl.const_mul (l / 2)).add hB).add hA2
  convert this using 1
  · funext y; simp [aux_decl_467]
  · simp only [logDef_132, id]
    field_simp
    ring

private lemma integral_log_le_of_measure_lem (f : ℝ → ℝ) (l A M Y : ℝ) (hY : 1 ≤ Y) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hf : IntervalIntegrable f MeasureTheory.volume 1 Y)
    (aux_sym_2202 : ∀ α : ℝ, 1 ≤ α → α * f α ≤ l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
      A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + sumDef_158 (1 / 2 + α))) :
    ∫ α in (1 : ℝ)..Y, f α ≤ l / 2 * Real.log Y +
      A * (Real.log Y ^ 2 / 4 - 9 / 10 * Real.log Y + 11 / 4) + 11 / 5 * M := by
  have hcont : ContinuousOn (logDef_132 l A M) (Set.uIcc 1 Y) := by
    intro x hx
    rw [Set.uIcc_of_le hY] at hx
    have hx1 := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold logDef_132
    fun_prop (disch := first | (intro h; nlinarith) | positivity)
  have h_step_51091 : IntervalIntegrable (logDef_132 l A M) MeasureTheory.volume 1 Y :=
    hcont.intervalIntegrable
  have h_step_38622 : IntervalIntegrable (fun α : ℝ => sumDef_158 (1 / 2 + α) / α) MeasureTheory.volume 1 Y := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hY]
    exact aux_lem_30112 Y
  have h_step_18528 : IntervalIntegrable (fun α : ℝ => logDef_132 l A M α + A * (sumDef_158 (1 / 2 + α) / α))
      MeasureTheory.volume 1 Y := h_step_51091.add (h_step_38622.const_mul A)
  have hle : ∀ α ∈ Set.Icc (1 : ℝ) Y, f α ≤ logDef_132 l A M α + A * (sumDef_158 (1 / 2 + α) / α) := by
    intro α hα
    have hα1 := hα.1
    have hα0 : 0 < α := by linarith
    have hL : Real.log ((α + 3 / 2) / (2 * Real.pi)) ≤
        Real.log α + 3 / (2 * α) - Real.log (2 * Real.pi) := by
      rw [Real.log_div (by linarith) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (show 0 < (α + 3 / 2) / α by positivity)
      rw [Real.log_div (by linarith) hα0.ne'] at h
      have e : (α + 3 / 2) / α - 1 = 3 / (2 * α) := by field_simp; ring
      linarith
    have h_step_30822 : Real.log ((α + 3 / 2) / (2 * Real.pi)) / (2 * α) ≤
        Real.log α / (2 * α) + 3 / (4 * α ^ 2) - Real.log (2 * Real.pi) / (2 * α) := by
      have e : Real.log α / (2 * α) + 3 / (4 * α ^ 2) - Real.log (2 * Real.pi) / (2 * α) =
          (Real.log α + 3 / (2 * α) - Real.log (2 * Real.pi)) / (2 * α) := by
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right hL (by positivity)
    have h1 : f α ≤ (l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + sumDef_158 (1 / 2 + α))) / α := by
      rw [le_div_iff₀ hα0, mul_comm]; exact aux_sym_2202 α hα1
    have h2 : (l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + sumDef_158 (1 / 2 + α))) / α =
        l / 2 * (1 / α) + M * (2 / (α - 1 / 2) - 2 / (α + 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / (2 * α)) + A * (sumDef_158 (1 / 2 + α) / α) := by
      have h3 : α - 1 / 2 ≠ 0 := by intro h; linarith
      have h4 : α + 1 / 2 ≠ 0 := by intro h; linarith
      have hm : (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) / α = 2 / (α - 1 / 2) - 2 / (α + 1 / 2) := by
        rw [div_add_div _ _ h4 h3, div_sub_div _ _ h3 h4, div_div,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero h4 h3) hα0.ne') (mul_ne_zero h3 h4)]
        ring
      rw [← hm]
      ring
    rw [h2] at h1
    have h5 := mul_le_mul_of_nonneg_left h_step_30822 hA
    simp only [logDef_132]
    linarith
  refine (intervalIntegral.integral_mono_on hY hf h_step_18528 hle).trans ?_
  rw [intervalIntegral.integral_add h_step_51091 (h_step_38622.const_mul A), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => deriv_lem_33 l A M x (by
      rw [Set.uIcc_of_le hY] at hx; linarith [hx.1])) h_step_51091]
  have aux_sym_6589 := integral_le_lem_13 Y hY
  have e1 : Real.log (1 - 1 / 2) - Real.log (1 + 1 / 2) = -Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    rw [one_div, Real.log_inv]
  have e2 : Real.log (Y - 1 / 2) ≤ Real.log (Y + 1 / 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_step_8188 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h3 := log_lt_lem_10
  have h_step_23083 := log_lt_lem_12
  have h_step_41747 : 0 ≤ Y⁻¹ := by positivity
  simp only [aux_decl_467, Real.log_one]
  rw [e1]
  nlinarith [mul_nonneg hM (sub_nonneg.2 e2), mul_nonneg hM (sub_pos.2 h3).le,
    mul_nonneg hA (sub_nonneg.2 aux_sym_6589), mul_nonneg hA h_step_41747,
    mul_nonneg hA (mul_nonneg h_step_8188 (sub_pos.2 h_step_23083).le)]

theorem integral_log_le_of_complex_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.auxDef_214 (fun s => ∏ j ∈ S, F j s)) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + ρ.im ^ 2)) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 * Real.log Y +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log Y ^ 2 / 4 - 9 / 10 * Real.log Y + 11 / 4) +
        11 / 5 * ∑ j ∈ S, (m j : ℝ) := by
  have h_step_37854 : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have aux_sym_7333 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hint : ∀ j ∈ S, IntervalIntegrable
      (fun α : ℝ => Core.complexSumDef_42 (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2))) MeasureTheory.volume 1 Y := by
    intro j hj
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hY]
    exact of_complex_deriv_lem_15 (F j) (hF j hj).1 (hF j hj).2.1 (hF j hj).2.2.1 Y
  rw [Finset.sum_congr rfl (fun j hj => integral_of_complex_deriv_lem (F j) (hF j hj).1 (hF j hj).2.1
    (hF j hj).2.2.1 Y hY), ← intervalIntegral.integral_finsetSum hint]
  have h_step_27662 : IntervalIntegrable
      (fun α : ℝ => ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)))
      MeasureTheory.volume 1 Y := by
    convert IntervalIntegrable.sum S hint using 1
    funext α
    simp [Finset.sum_apply]
  refine integral_log_le_of_measure_lem _ _ _ _ Y hY h_step_37854 aux_sym_7333 h_step_27662 (fun α hα => ?_)
  have hα0 : 0 < α := by linarith
  have key : ∀ j ∈ S, α * Core.complexSumDef_42 (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)) =
      Core.complexSumDef_42 (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) := by
    intro j _
    unfold Core.complexSumDef_42
    rw [← tsum_mul_left]
    congr 1
    funext ρ
    have : 0 < α ^ 2 + (ρ : ℂ).im ^ 2 := by nlinarith [sq_nonneg (ρ : ℂ).im]
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl key]
  exact log_sum_le_of_complex_lem S F c m a b Q hF hsym α (by linarith)

end AuxNs1312
end AuxNs288
