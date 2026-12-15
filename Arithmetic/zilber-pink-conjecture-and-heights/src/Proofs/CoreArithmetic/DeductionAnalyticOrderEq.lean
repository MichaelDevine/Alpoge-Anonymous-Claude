import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ZetaLSeries.DeductionZetaLseriesSumPart2
import Proofs.ZetaLSeries.DeductionAnalyticOrderNorm
import Proofs.ZetaLSeries.DeductionNormNeZero
import Proofs.ZetaLSeries.DeductionSum418
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart9
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart8
import Proofs.CoreArithmetic.DeductionNormLe894
import Proofs.CoreArithmetic.DeductionNormIntegralLe
import Proofs.ConvexMeasure.DeductionAnalyticOrderEq
import Proofs.ZetaLSeries.DeductionSuppTotDeg
import Proofs.ZetaLSeries.DeductionLseriesEq
import Proofs.CoreArithmetic.DeductionAnalyticOrderNormPart3

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private theorem analytic_order_eq_zero_of_diff_lem (F : ℂ → ℂ) (hd : Differentiable ℂ F) (hG : Core.IsExpNormExistsPred18 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (g : ℂ → ℝ) (C : ℝ)
    (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ) (hg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ C * (1 / (1 + ρ.im ^ 2))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ) := by
  refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) (fun ρ => ?_)
    ((analytic_order_eq_zero_of_diff_lem_4 F hd hG hz).mul_left C)
  have h1 := mul_le_mul_of_nonneg_left (hg ρ ρ.2)
    (by positivity : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ))
  calc _ ≤ _ := h1
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by ring

private theorem core_arithmetic_le_of_analytic_order_lem (F : ℂ → ℂ) (g g' : ℂ → ℝ) (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ)
    (hgg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ g' ρ)
    (hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ)) :
    Core.analyticOrderSumDef_2 F g ≤ Core.analyticOrderSumDef_2 F g' := by
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ ≤
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ :=
    fun ρ => mul_le_mul_of_nonneg_left (hgg ρ ρ.2) (by positivity)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) hle hs) hs

private theorem norm_le_lem_848 (ρ : ℂ) (hρ : ρ.re = 1 / 2) : (1 + ρ.im ^ 2) / 4 ≤ ‖ρ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hρ]
  nlinarith [sq_nonneg ρ.im]

private theorem convex_measure_prop_of_norm_sum_lem_2 (ρ : ℂ) : 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2) ≤ 3 / 2 * (1 / (1 + ρ.im ^ 2)) := by
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ρ.im])

private theorem sum_mem_lem_1056 {ι : Type*} (S : Finset ι) (w : ι → ℂ) (c : ι → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Iic N, (∑ j ∈ S, w j * c j n) * (z - n) =
      ∑ j ∈ S, w j * ∑ n ∈ Finset.Iic N, c j n * (z - n) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun n _ => by ring))

private theorem sum_mem_lem_1864 {ι : Type*} (S : Finset ι) (w R R' μ : ι → ℂ) (h t : ℂ) :
    (∑ j ∈ S, w j * R' j - ∑ j ∈ S, w j * R j) - h * (∑ j ∈ S, w j * μ j) * t =
      ∑ j ∈ S, w j * ((R' j - R j) - h * μ j * t) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem log_norm_le_of_prod_lem_4 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) :
    ∑ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      (∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
        3 * (∑ j ∈ S, (m j : ℝ)) := by
  have hP := log_sum_le_of_prod_lem_6 S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have hj : ∀ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      2 * Core.analyticOrderSumDef_2 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro j h_mem_hyp_3684
    obtain ⟨hd, hG, hz, -⟩ := hF j h_mem_hyp_3684
    have hs := analytic_order_eq_zero_of_diff_lem (F j) hd hG hz (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) (3 / 2)
      (fun ρ _ => by positivity) (fun ρ _ => convex_measure_prop_of_norm_sum_lem_2 ρ)
    calc Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
        ≤ Core.analyticOrderSumDef_2 (F j) (fun ρ => 2 * (3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2))) :=
          core_arithmetic_le_of_analytic_order_lem _ _ _ (fun ρ _ => by positivity) (fun ρ hρ => Core.norm_le_lem_100 ρ (hz ρ hρ))
            ((hs.mul_left 2).congr (fun ρ => by ring))
      _ = 2 * Core.analyticOrderSumDef_2 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
          unfold Core.analyticOrderSumDef_2
          rw [← tsum_mul_left]
          congr 1
          funext ρ
          ring
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have hM : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have diff_on_diff_exists_lem_8 : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three])
  have core_arithmetic_eq_lem_15176 : sumDef_418 (1 / 2 + 3 / 2) ≤ 11 / 10 := norm_le_lem_328 _ (by norm_num)
  have hX := mul_le_mul_of_nonneg_left
    (by linarith : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + sumDef_418 (1 / 2 + 3 / 2) ≤ 11 / 10) hA
  have hnum : (1 : ℝ) / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) = 3 / 2 := by norm_num
  rw [hnum] at hP
  calc ∑ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
      ≤ ∑ j ∈ S, 2 * Core.analyticOrderSumDef_2 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) :=
        Finset.sum_le_sum hj
    _ = 2 * ∑ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith [hP, hX]

private theorem log_norm_sum_le_lem_2 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : Core.IsLseriesDiffExpExistsPred F c m a b Q) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (val_fld_5822 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, c n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n)) -
      (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ((m : ℝ) * (Real.log (x + h) + 1) + ((a + b : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
        √(x + h) * Core.analyticOrderSumDef_2 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderSumDef_2 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
  obtain ⟨hd, hG, hz, -⟩ := id hF
  have hG' : Core.IsExpNormExistsPred18 F := hG
  have h2 : F 2 ≠ 0 := fun h0 => by
    have := hz 2 h0
    norm_num at this
  have hxh : 2 ≤ x + h := by linarith
  have hxy : x ≤ x + h := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  rw [Core.zeta_lseries_prop_of_sum_lem_4 F c m a b Q hF (x + h) hxh, Core.zeta_lseries_prop_of_sum_lem_4 F c m a b Q hF x hx]
  have hS : ∀ z : ℝ, 2 ≤ z → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * Core.integralDef_8 z ρ) := fun z hz2 =>
    Core.analytic_order_eq_zero_of_diff_norm_lem F hd hG' 2 h2 (Core.integralDef_8 z) _
      (fun ρ hρ => Core.CoreArithmeticNs210.norm_le_lem_522 z hz2 ρ (hz ρ hρ))
  have IsConvexMeasureExistsPred82 : Core.analyticOrderSumDef F (Core.integralDef_8 (x + h)) - Core.analyticOrderSumDef F (Core.integralDef_8 x) =
      Core.analyticOrderSumDef F (fun ρ => Core.integralDef_8 (x + h) ρ - Core.integralDef_8 x ρ) := by
    unfold Core.analyticOrderSumDef
    rw [← (hS _ hxh).tsum_sub (hS _ hx)]
    congr 1
    funext ρ
    ring
  have h1 : Core.integralDef_8 (x + h) 1 - Core.integralDef_8 x 1 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) := by
    rw [core_arithmetic_eq_lem_24124 x (x + h) hx hxy]
    push_cast
    ring
  have key : ∀ PolynomialRingsNs244 P1' P0 h_step_hyp_62978 E E' O O' Z Z' : ℂ, P1' - PolynomialRingsNs244 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) →
      ((m : ℂ) * (P1' + h_step_hyp_62978) - (a : ℂ) * E' - (b : ℂ) * O' - Z') -
        ((m : ℂ) * (PolynomialRingsNs244 + P0) - (a : ℂ) * E - (b : ℂ) * O - Z) -
        (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) =
      (m : ℂ) * (h_step_hyp_62978 - P0) - (a : ℂ) * (E' - E) - (b : ℂ) * (O' - O) - (Z' - Z) := by
    intro PolynomialRingsNs244 P1' P0 h_step_hyp_62978 E E' O O' Z Z' H
    linear_combination (m : ℂ) * H
  rw [key _ _ _ _ _ _ _ _ _ _ h1, IsConvexMeasureExistsPred82]
  have prop_fld_1538 : ‖Core.integralDef_8 (x + h) 0 - Core.integralDef_8 x 0‖ ≤ h * (Real.log (x + h) + 1) := by
    have := log_norm_le_lem x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hE : ‖∑' k : ℕ, Core.integralDef_8 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.integralDef_8 x (-(2 * (k : ℂ)))‖ ≤
      h * (Real.log (x + h) + 1) := by
    have := log_norm_le_of_sum_lem x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hO : ‖∑' k : ℕ, Core.integralDef_8 (x + h) (-(2 * (k : ℂ) + 1)) -
      ∑' k : ℕ, Core.integralDef_8 x (-(2 * (k : ℂ) + 1))‖ ≤ 3 / 2 * h := by
    have := norm_le_of_sum_lem_40 x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this

  have hmn0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) :=
    fun ρ _ => le_min (by positivity) (div_nonneg val_fld_2864 (sq_nonneg _))
  have h_step_hyp_19562 : ∀ ρ : ℂ, F ρ = 0 → min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ 4 * T * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hq := norm_le_lem_848 ρ (hz ρ hρ)
    calc min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ T / ‖ρ‖ ^ 2 := min_le_right _ _
      _ ≤ T / ((1 + ρ.im ^ 2) / 4) := div_le_div_of_nonneg_left val_fld_2864 (by positivity) hq
      _ = 4 * T * (1 / (1 + ρ.im ^ 2)) := by field_simp
  have h_step_hyp_25328 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ 1 / ‖ρ * (ρ + 1)‖ := fun ρ _ => by positivity
  have h_step_hyp_17276 : ∀ ρ : ℂ, F ρ = 0 → 1 / ‖ρ * (ρ + 1)‖ ≤ 3 * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    calc 1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := Core.norm_le_lem_100 ρ (hz ρ hρ)
      _ ≤ 2 * (3 / 2 * (1 / (1 + ρ.im ^ 2))) := by gcongr; exact convex_measure_prop_of_norm_sum_lem_2 ρ
      _ = 3 * (1 / (1 + ρ.im ^ 2)) := by ring
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := analytic_order_eq_zero_of_diff_lem F hd hG' hz _ _ hmn0 h_step_hyp_19562
  have hsi := analytic_order_eq_zero_of_diff_lem F hd hG' hz _ _ h_step_hyp_25328 h_step_hyp_17276
  have hΔ : ∀ ρ : ℂ, F ρ = 0 → ‖Core.integralDef_8 (x + h) ρ - Core.integralDef_8 x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
    intro ρ hρ
    refine (norm_le_lem_894 x h hx hh ρ (hz ρ hρ)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_right hT (sq_nonneg _))) (Real.sqrt_nonneg _)) _) hh.le
  have matrixLinearDef_1242 : Core.analyticOrderSumDef_2 F (fun ρ => h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖)) =
      h * (√(x + h) * Core.analyticOrderSumDef_2 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderSumDef_2 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    unfold Core.analyticOrderSumDef_2
    calc _ = ∑' ρ : {ρ : ℂ // F ρ = 0}, ((h * √(x + h)) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) + (4 * h) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (1 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) := tsum_congr (fun ρ => by ring)
      _ = _ := by
          rw [(polynomial_rings_eq_of_mvpoly_poly_lem_560.mul_left _).tsum_add (hsi.mul_left _), tsum_mul_left, tsum_mul_left]
          ring
  have finrank_le_lem_260 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      (h * (√(x + h) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) + 4 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) :=
    ((polynomial_rings_eq_of_mvpoly_poly_lem_560.mul_left (h * √(x + h))).add (hsi.mul_left (4 * h))).congr (fun ρ => by ring)
  have hzb : ‖Core.analyticOrderSumDef F (fun ρ => Core.integralDef_8 (x + h) ρ - Core.integralDef_8 x ρ)‖ ≤
      h * (√(x + h) * Core.analyticOrderSumDef_2 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderSumDef_2 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    rw [← matrixLinearDef_1242]
    exact (Core.analytic_order_norm_eq_zero_lem F _).trans (core_arithmetic_le_of_analytic_order_lem F _ _ (fun ρ _ => norm_nonneg _) hΔ finrank_le_lem_260)
  have hL : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  calc _ ≤ ‖(m : ℂ) * (Core.integralDef_8 (x + h) 0 - Core.integralDef_8 x 0)‖ +
        ‖(a : ℂ) * (∑' k : ℕ, Core.integralDef_8 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.integralDef_8 x (-(2 * (k : ℂ))))‖ +
        ‖(b : ℂ) * (∑' k : ℕ, Core.integralDef_8 (x + h) (-(2 * (k : ℂ) + 1)) -
          ∑' k : ℕ, Core.integralDef_8 x (-(2 * (k : ℂ) + 1)))‖ +
        ‖Core.analyticOrderSumDef F (fun ρ => Core.integralDef_8 (x + h) ρ - Core.integralDef_8 x ρ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ (m : ℝ) * (h * (Real.log (x + h) + 1)) + (a : ℝ) * (h * (Real.log (x + h) + 1)) +
        (b : ℝ) * (3 / 2 * h) + h * (√(x + h) * Core.analyticOrderSumDef_2 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderSumDef_2 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
    _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hh.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hh.le) hL]

theorem norm_sum_mem_of_prod_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (val_fld_5822 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, (∑ j ∈ S, w j * c j n) * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n) * ((x : ℂ) - n)) -
      (h : ℂ) * (∑ j ∈ S, w j * (m j : ℂ)) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ω * (√(x + h) * coreArithmeticDef_1506 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T +
        4 * ((∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
          3 * (∑ j ∈ S, (m j : ℝ))) +
        (∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨ideal_zmod_eventually_lem, hj0⟩
  · simp [coreArithmeticDef_1506]
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hw ideal_zmod_eventually_lem hj0)
  rw [sum_mem_lem_1056 S w c _ _, sum_mem_lem_1056 S w c _ _]
  have e := sum_mem_lem_1864 S w (fun j => ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n))
    (fun j => ∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n)) (fun j => (m j : ℂ)) (h : ℂ)
    ((x + h / 2 - 3 / 2 : ℝ) : ℂ)
  beta_reduce at e
  rw [e]
  have hB := fun j (hj : j ∈ S) => log_norm_sum_le_lem_2 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x h T hx hh val_fld_5822 hT
  have val_fld_588 := log_norm_le_of_prod_lem S F c m a b Q hF hsym T val_fld_5822
  have hZ2 := log_norm_le_of_prod_lem_4 S F c m a b Q hF hsym
  calc _ ≤ ∑ j ∈ S, ‖w j * ((∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n) -
          ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n)) - (h : ℂ) * (m j : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ω * (h * ((m j : ℝ) * (Real.log (x + h) + 1) +
          ((a j + b j : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * Core.analyticOrderSumDef_2 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖))) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul (hw j hj) (hB j hj) (norm_nonneg _) hω
    _ = h * ω * ((∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
          (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * ∑ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * ∑ j ∈ S, Core.analyticOrderSumDef_2 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh.le hω)
        nlinarith [mul_le_mul_of_nonneg_left val_fld_588 (Real.sqrt_nonneg (x + h))]

end ConvexMeasureNs364
end Deduction
