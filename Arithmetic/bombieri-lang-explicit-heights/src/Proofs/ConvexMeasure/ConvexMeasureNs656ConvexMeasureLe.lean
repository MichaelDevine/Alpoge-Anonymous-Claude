import Proofs.ComplexAnalytic.ComplexAnalyticNs42ContEq50
import Proofs.CoreArithmetic.CoreArithmeticNs1692SumMem394
import Proofs.ConvexMeasure.ConvexMeasureNs1164NormLe1186

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs656

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs596
  Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ComplexAnalyticNs42

variable {n : ℕ}

def IsConvexMeasureLePred24 (A : ℝ) (y : Space2 n) : ℝ := if matrixNormSumDef y < 1 / 16 then A * matrixNormSumDef y else if matrixNormSumDef y < 1 then A else 0

theorem polynomial_rings_le_lem_1180 (y : Space2 n) : 0 ≤ matrixNormSumDef y := Finset.sum_nonneg fun i _ => by positivity

theorem norm_le_lem_1186 (y : Space2 n) : ‖y‖ ^ 2 ≤ matrixNormSumDef y := by
  have h : ‖y‖ ≤ Real.sqrt (matrixNormSumDef y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = matrixNormSumDef y := Real.sq_sqrt (polynomial_rings_le_lem_1180 y)

def IsExpIntegralLePred (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : Space2 n) 1, ENNReal.ofReal (matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : Space2 n) 1))


theorem convex_measure_le_lem_2600 {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem log_le_of_measurable_exp_lem {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : MeasurableSet Ω) {F v : Space2 n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * IsConvexMeasureLePred24 A y) :
    mass_2 Ω F (fun y => v y - l / 4 * matrixNormSumDef y + ((n : ℝ) + 1 / 2) * Real.log (matrixNormSumDef y + ε ^ 2)) ≤
      IsExpIntegralLePred n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have matrix_linear_exists_lem_288 : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2)))) ≤
      (ball (0 : Space2 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := polynomial_rings_le_lem_1180 y
    have hpos : 0 < matrixNormSumDef y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2))) ≤
        4 / l * n * IsConvexMeasureLePred24 A y * (Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : matrixNormSumDef y < 1
    · have hy1 : y ∈ ball (0 : Space2 n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [norm_le_lem_1186 y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have matrix_linear_eq_lem_5150 : Real.exp (l / 4 * matrixNormSumDef y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : matrixNormSumDef y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [IsConvexMeasureLePred24, h2, ↓reduceIte]
        have hm := convex_measure_le_lem_2600 (n := n) hN ε
        calc 4 / l * n * (A * matrixNormSumDef y) * (Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y * (matrixNormSumDef y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [IsConvexMeasureLePred24, h2, h1, ↓reduceIte]
        have h_norm_lt_hyp_22 : (matrixNormSumDef y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (matrixNormSumDef y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * matrixNormSumDef y) * (matrixNormSumDef y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ matrixNormSumDef y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [IsConvexMeasureLePred24, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold mass_2 IsExpIntegralLePred
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : Space2 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' h_step_hyp_61992 matrix_linear_exists_lem_288
    _ ≤ ∫⁻ y, (ball (0 : Space2 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : Space2 n) 1,
        (ENNReal.ofReal (c₀ * matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : Space2 n) 1, ENNReal.ofReal (matrixNormSumDef y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : Space2 n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem diff_on_diff_prop_of_exp_norm_lem (hL : IsMatrixExistsPred148) (hP : IsConvexMeasureIffPred16) (h_step_hyp_16000 : IsDiffOnDiffNormExistsPred4) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : Space2 n → ℝ}
    (core_arithmetic_eq_lem_15176 : ContDiffOn ℝ ∞ v (ball 0 R)) (h_le_hyp_790 : ∀ y ∈ ball (0 : Space2 n) R, ∀ u, l * matrixNormSumDef u ≤ derivDef_60 v y u)
    {g : Space2 n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (matrix_linear_eq_lem_5466 : ∀ y ∈ ball (0 : Space2 n) R, ∀ j, ‖derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (-v y) ≤ IsConvexMeasureLePred24 A y) :
    ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      mass_2 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * matrixNormSumDef y + ((n : ℝ) + 1 / 2) * Real.log (matrixNormSumDef y + ε ^ 2)) ≤
        2 * IsExpIntegralLePred n l A := by
  set Ω : Set (Space2 n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : Space2 n → ℝ := fun y => v y + (-(l / 2)) * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2)
  set φ : Space2 n → ℝ := fun y => l / 4 * matrixNormSumDef y
  set F : Space2 n → ℝ := fun y => 4 / l * ∑ j, ‖derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2
  have h_step_hyp_28606 : IsOpen Ω := isOpen_ball
  have h_log_hyp_482 : ContDiff ℝ ∞ (fun y : Space2 n => Real.log (matrixNormSumDef y + ε ^ 2)) :=
    cont_eq_lem_50.add contDiff_const |>.log fun y => by have := polynomial_rings_le_lem_1180 y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (core_arithmetic_eq_lem_15176.add (contDiffOn_const.mul cont_eq_lem_50.contDiffOn)).add (contDiffOn_const.mul h_log_hyp_482.contDiffOn)
  have hw : IsConvexMeasureLePred104 Ω w := by
    refine complex_analytic_prop_lem_38 hP h_step_hyp_28606 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (core_arithmetic_eq_lem_15176.contDiffAt (h_step_hyp_28606.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : Space2 n => -(l / 2) * matrixNormSumDef y) y :=
      contDiffAt_const.mul (cont_eq_lem_50.contDiffAt.of_le (by simp))
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ContDiffAt ℝ 2 (fun y : Space2 n => k * Real.log (matrixNormSumDef y + ε ^ 2)) y :=
      contDiffAt_const.mul (h_log_hyp_482.contDiffAt.of_le (by simp))
    have e1 := matrix_linear_eq_lem_13148 (f := fun y => v y + -(l / 2) * matrixNormSumDef y) (hvy.add hn2) polynomial_rings_mem_of_mvpoly_poly_lem_170 u
    have e2 := matrix_linear_eq_lem_13148 (f := v) hvy hn2 u
    have matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_3230 ((cont_eq_lem_50 (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have matrix_linear_eq_lem_662 := matrix_linear_eq_lem_3230 (h_log_hyp_482.contDiffAt (x := y) |>.of_le (by simp)) k u
    have matrix_linear_eq_lem_8308 := log_le_lem_430 hL hε y u
    have core_arithmetic_eq_lem_18972 := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * matrixNormSumDef y) + (fun y => k * Real.log (matrixNormSumDef y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * matrixNormSumDef y) = v + (fun y => -(l / 2) * matrixNormSumDef y) from rfl, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972]
    have := h_le_hyp_790 y hy u
    have hu := polynomial_rings_le_lem_1180 u
    nlinarith [mul_nonneg hk matrix_linear_eq_lem_8308]
  have hD : CoreArithmeticNs2390 Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul cont_eq_lem_50.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen h_step_hyp_28606 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold derivDef_32
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [matrix_linear_eq_lem_3230 ((cont_eq_lem_50 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (polynomial_rings_le_lem_1180 u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (h_step_hyp_28606.mem_nhds hy)).differentiableAt (by simp)
      rw [matrix_linear_eq_lem_3230 ((cont_eq_lem_50 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := norm_le_lem_336 hdiff u
      calc ‖derivDef_32 g y u‖ ^ 2 ≤ (∑ j, ‖derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2) * matrixNormSumDef u := this
        _ = F y * (l / 4 * matrixNormSumDef u) := by simp only [F]; field_simp
  obtain ⟨h, hh, h_sum_hyp_258⟩ := h_step_hyp_16000 n Ω g F φ w (Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.CoreArithmeticNs1692.core_arithmetic_prop_lem_1426 hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have h_step_hyp_42620 : (w + φ) = fun y => v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← h_step_hyp_42620]
  refine h_sum_hyp_258.trans ?_
  gcongr
  rw [h_step_hyp_42620]
  refine log_le_of_measurable_exp_lem hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, IsConvexMeasureLePred24 A y := by
        gcongr with j
        exact matrix_linear_eq_lem_5466 y hy j
    _ = 4 / l * n * IsConvexMeasureLePred24 A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs656
