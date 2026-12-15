import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.CoreArithmetic.DeductionAnalyticOrderNormPart2
import Proofs.ZetaLSeries.DeductionSumEq26
import Proofs.ZetaLSeries.DeductionNormNeZero
import Proofs.ZetaLSeries.DeductionZetaLseriesLe
import Proofs.CoreArithmetic.DeductionCoreArithmeticNe

namespace Deduction
namespace Core

open Complex

theorem analytic_order_norm_eq_zero_lem (F : ℂ → ℂ) (g : ℂ → ℂ) : ‖analyticOrderSumDef F g‖ ≤ analyticOrderSumDef_2 F (fun ρ => ‖g ρ‖) := by
  unfold analyticOrderSumDef analyticOrderSumDef_2
  have hn : ∀ ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ =
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖ := by
    intro ρ; rw [norm_mul, Complex.norm_natCast]
  by_cases hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖)
  · calc _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hn] using hs)
      _ = _ := by simp only [hn]
  · have h2 : ¬ Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
      intro h; apply hs
      have := summable_norm_iff.mpr h
      simpa only [hn] using this
    rw [tsum_eq_zero_of_not_summable h2, norm_zero]
    exact tsum_nonneg (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

theorem norm_le_lem_100 (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
  rw [norm_mul]
  have hA : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have hB : ‖ρ + 1‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, hρ]
    simp only [Complex.one_re, Complex.one_im]; ring
  have h_ne_zero_hyp_1368 : 0 < ‖ρ‖ := by
    apply norm_pos_iff.mpr; intro h; rw [h] at hρ; norm_num at hρ
  have hB0 : 0 < ‖ρ + 1‖ := by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hρ, Complex.one_re, Complex.zero_re] at this; norm_num at this
  have hD : 0 < (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by positivity
  have hAB : (‖ρ‖ * ‖ρ + 1‖) ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
    rw [mul_pow, hA, hB]
  have key : (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by positivity
    have := mul_self_lt_mul_self h0 hcon
    nlinarith [sq_nonneg ρ.im, mul_nonneg (sq_nonneg ρ.im) (sq_nonneg ρ.im)]
  calc 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 3 / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hD]; linarith
    _ = 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by ring

theorem lseries_log_le_of_norm_lem (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) (hQ : 1 ≤ Q)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) :
    (logDef_58 m a b Q 2 - LSeries c 2).re ≤
      Real.log Q / 2 + 3 / 2 * (m : ℝ) + 3 / 2 * ((a + b : ℕ) : ℝ) := by
  have h2 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  have h3 : ((3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 + 1 := by push_cast; ring
  have hA := log_abs_le_lem_50 2 0 le_rfl (by norm_num)
  have hB := log_abs_le_lem_50 3 0 (by norm_num) le_rfl
  rw [h2] at hA
  rw [h3] at hB
  simp only [abs_zero, zero_add] at hA hB
  have hL := lseries_norm_le_lem_6 c _ hc 2 (by norm_num)
  have h_log_hyp_240 : -(LSeries c 2).re ≤ ‖LSeries c 2‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have diff_on_diff_exists_lem_8 := Real.log_two_lt_d9
  have hab : ((a + b : ℕ) : ℝ) = a + b := by push_cast; ring
  have e : (logDef_58 m a b Q 2 - LSeries c 2).re = 3 / 2 * (m : ℝ) + Real.log Q / 2 +
      (a : ℝ) * (logDeriv Gammaℝ 2).re + (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re -
        (LSeries c 2).re := by
    unfold logDef_58
    have em : (m : ℂ) * (1 / 2 + 1 / (2 - 1)) = ((3 / 2 * (m : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have eq : (Real.log Q : ℂ) / 2 = ((Real.log Q / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [em, eq, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_natCast a,
      ← Complex.ofReal_natCast b, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [e]
  have ha : (a : ℝ) * (logDeriv Gammaℝ 2).re ≤ (a : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have hb : (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re ≤ (b : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have ha' : (a : ℝ) * Real.log 2 ≤ (a : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hb' : (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [hab] at hL ⊢
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  linarith

private theorem norm_le_lem_470 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : IsLseriesDiffExpExistsPred F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ‖analyticOrderSumDef F (integralDef_8 x)‖ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
      analyticOrderSumDef_2 F (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) := by
  obtain ⟨hd, hg, hz, -, -, -⟩ := hF
  set K : ℝ := x ^ (3 / 2 : ℝ) + 4 * x with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set h : ℂ → ℝ := fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)
    with hh
  have h0 : ∀ ρ, 0 ≤ h ρ := fun ρ => by simp only [hh]; positivity
  have h2 : F 2 ≠ 0 := by
    intro h2; have := hz 2 h2; norm_num at this
  have hbound : ∀ ρ : ℂ, F ρ = 0 → ‖((h ρ : ℝ) : ℂ)‖ ≤ 10 * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    intro ρ hρ
    have core_arithmetic_eq_of_has_deriv_lem_2 := hz ρ hρ
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 ρ)]
    have hn : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, core_arithmetic_eq_of_has_deriv_lem_2]; ring
    have h1 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ρ]) (by norm_num)
    have hp : 0 < (1 + ‖ρ‖) ^ 2 := by positivity
    have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = 1 / (1 + ‖ρ‖) ^ 2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
    have h_step_hyp_15138 : 0 < ((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2 := by positivity
    have h4 : h ρ ≤ 10 * (1 / (1 + ‖ρ‖) ^ 2) := by
      simp only [hh]
      rw [div_le_iff₀ h_step_hyp_15138, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [norm_nonneg ρ, sq_nonneg (‖ρ‖ - 1), sq_nonneg ρ.im]
    rw [h3] at h1
    nlinarith
  have hsC := analytic_order_eq_zero_of_diff_norm_lem F hd hg 2 h2 (fun ρ => ((h ρ : ℝ) : ℂ)) 10 hbound
  have h_lt_hyp_96 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    rw [← Complex.summable_ofReal]
    refine hsC.congr (fun ρ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  have h_abs_hyp_36 : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖integralDef_8 x ρ‖ ≤
      2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    intro ρ
    have core_arithmetic_eq_of_has_deriv_lem_2 := hz ρ ρ.2
    have e1 := norm_le_lem_1122 x hx ρ core_arithmetic_eq_of_has_deriv_lem_2
    have e2 := norm_le_lem_100 ρ core_arithmetic_eq_of_has_deriv_lem_2
    have matrix_linear_eq_lem_9940 : 2 * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) = 2 * h ρ := by
      simp only [hh]; norm_num
    have matrix_linear_eq_lem_662 : ‖integralDef_8 x ρ‖ ≤ 2 * K * h ρ := by
      calc ‖integralDef_8 x ρ‖ ≤ K / ‖(ρ : ℂ) * (ρ + 1)‖ := e1
        _ = K * (1 / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
        _ ≤ K * (2 * h ρ) := by rw [← matrix_linear_eq_lem_9940]; exact mul_le_mul_of_nonneg_left e2 hK0
        _ = 2 * K * h ρ := by ring
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662
      (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt F (ρ : ℂ)))
    calc _ ≤ _ := this
      _ = _ := by ring
  have hsL : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖integralDef_8 x ρ‖) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) h_abs_hyp_36
      (h_lt_hyp_96.mul_left (2 * K))
  calc ‖analyticOrderSumDef F (integralDef_8 x)‖ ≤ analyticOrderSumDef_2 F (fun ρ => ‖integralDef_8 x ρ‖) := analytic_order_norm_eq_zero_lem F _
    _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, 2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) :=
        Summable.tsum_le_tsum h_abs_hyp_36 hsL (h_lt_hyp_96.mul_left _)
    _ = 2 * K * analyticOrderSumDef_2 F h := by rw [tsum_mul_left]; rfl

theorem log_norm_le_of_prod_lem_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ j ∈ S, ‖analyticOrderSumDef (F j) (integralDef_8 x)‖ ≤
      (x ^ (3 / 2 : ℝ) + 4 * x) *
        (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
  have hd := lseries_sum_mem_of_prod_lem S F c m a b Q hF hsym 2 0 (by norm_num)
  have e : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  rw [e] at hd
  calc ∑ j ∈ S, ‖analyticOrderSumDef (F j) (integralDef_8 x)‖
      ≤ ∑ j ∈ S, 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          analyticOrderSumDef_2 (F j) (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) :=
        Finset.sum_le_sum (fun j hj =>
          norm_le_lem_470 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x hx)
    _ = 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (logDef_58 (m j) (a j) (b j) (Q j) 2 - LSeries (c j) 2).re := by
        rw [← Finset.mul_sum, hd]
    _ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (Real.log (Q j) / 2 + 3 / 2 * (m j : ℝ) + 3 / 2 * ((a j + b j : ℕ) : ℝ)) := by
        gcongr with j hj
        obtain ⟨-, -, -, hQ, hc, -⟩ := hF j hj
        exact lseries_log_le_of_norm_lem (c j) (m j) (a j) (b j) (Q j) hQ hc
    _ = (x ^ (3 / 2 : ℝ) + 4 * x) *
          (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast; ring

end Core
end Deduction
