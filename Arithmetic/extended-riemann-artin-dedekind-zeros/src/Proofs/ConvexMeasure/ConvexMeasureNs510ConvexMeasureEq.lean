module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs510

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_eq_lem_2684 {f g Θ : w.A.M.F} (h : tensorLiouvilleDef_126 f (g ⊞₂ Θ) ≤ tensorLiouvilleDef_126 f g + tensorLiouvilleDef_126 f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := ConvexMeasureNs1564.convex_measure_le_lem_2584 f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem convex_measure_le_lem_116 {X : Type} [MetricSpace X] [CoreArithmeticNs176 X] (a b : X) :
    dist (CoreArithmeticNs176.mid a b) a ≤ dist a b / 2 ∧ dist (CoreArithmeticNs176.mid a b) b ≤ dist a b / 2 := by
  have h1 := CoreArithmeticNs176.tendsto_le_lem_12 a b a
  have h2 := CoreArithmeticNs176.tendsto_le_lem_12 a b b
  rw [dist_self, dist_comm a (CoreArithmeticNs176.mid a b)] at h1
  rw [dist_self, dist_comm b (CoreArithmeticNs176.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := CoreArithmeticNs176.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := CoreArithmeticNs176.mid a b) (y := b)]

theorem convex_measure_le_lem_3952 {X : Type} [MetricSpace X] [CoreArithmeticNs176 X] {a b b' m IsNatDegLePred24 : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (CoreArithmeticNs176.mid a b) a)
    (hb : dist m IsNatDegLePred24 ≤ dist (CoreArithmeticNs176.mid a b) b) (h_eq_hyp_696 : dist IsNatDegLePred24 b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (CoreArithmeticNs176.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := convex_measure_le_lem_116 a b
  have matrix_linear_mem_lem_2736 : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m IsNatDegLePred24 b').trans (by linarith [hb.trans log_sum_prod_exists_lem])
  have hc := CoreArithmeticNs176.tendsto_le_lem_12 a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have polynomialRingsDef_692 : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have artin_galois_le_lem_2234 : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem abelian_heights_le_lem_264 (hT : IsTendstoEqPred20 sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (core_arithmetic_exists_lem_828 : 0 ≤ d) :
    √((2 * (√s * tendstoDef sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * tendstoDef sc 2) + 2 * √(6 * s / sc.T))) ≤
      tendstoDef sc 3 * √s := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_hyp_348 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with h_step_hyp_60652
  have e2 : tendstoDef sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have matrix_linear_eq_lem_9940 : tendstoDef sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, matrix_linear_eq_lem_9940]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with val_fld_1674
  set PolynomialRingsNs606 := T ^ (-((1 / 3 : ℝ) ^ 3)) with val_fld_2138
  set t := T ^ (1 / 1000 : ℝ) with ht
  have h_lt_hyp_62 : 0 < E2 := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_13056 : 0 < PolynomialRingsNs606 := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_2436 : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_sqrt_hyp_48 : √T * √T = T := Real.mul_self_sqrt val_fld_2864.le
  have h_le_hyp_3612 : 0 < √T := Real.sqrt_pos.2 val_fld_2864
  have h_eq_hyp_8478 : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := h_log_hyp_348
  have h_le_hyp_5444 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h_eq_hyp_8478
  have h_le_hyp_1738 : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg val_fld_2864.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have h_le_hyp_7340 : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [h_le_hyp_1738, div_le_div_iff₀ val_fld_2864 h_le_hyp_3612]
    nlinarith
  have h_step_hyp_16132 : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [val_fld_1674, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_7584 : 6 / T ≤ E2 ^ 2 := by
    rw [h_step_hyp_16132]
    exact h_le_hyp_7340.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_lt_hyp_2168 : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt h_le_hyp_7584
      _ = E2 := Real.sqrt_sq h_lt_hyp_62.le
  have h_eq_hyp_506 : 0 ≤ √t := Real.sqrt_nonneg t
  have h_step_hyp_32506 : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt core_arithmetic_eq_lem_1284
  have h_norm_lt_hyp_22 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_hyp_58374 : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_step_hyp_5194 : PolynomialRingsNs606 ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [val_fld_2138, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_4810 : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_log_hyp_348
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have h_eq_hyp_322 : 48 * (E2 * √t) ≤ PolynomialRingsNs606 ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have mvpoly_poly_tot_deg_le_lem_206 : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = PolynomialRingsNs606 ^ 2 := by
      rw [h_step_hyp_58374, h_step_hyp_5194, val_fld_1674, ← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (h_le_hyp_4810.trans hc) hpos
      _ = PolynomialRingsNs606 ^ 2 := by rw [mul_comm]; exact mvpoly_poly_tot_deg_le_lem_206
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have h_eq_hyp_2206 : r ^ 2 = s := Real.sq_sqrt hs0
  have h_step_hyp_28952 : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have h_step_hyp_3796 : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [h_step_hyp_28952]
  rw [h_step_hyp_3796] at hd
  have h_le_hyp_6436 : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have h_dvd_hyp_98 : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have h_step_hyp_8888 : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (h_le_hyp_2436.trans h_step_hyp_32506) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have mvpoly_poly_tot_deg_le_lem_206 : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (PolynomialRingsNs606 * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * PolynomialRingsNs606 ^ 2 := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity)
      _ = (PolynomialRingsNs606 * r) ^ 2 := by ring
  calc _ ≤ √((PolynomialRingsNs606 * r) ^ 2) := Real.sqrt_le_sqrt mvpoly_poly_tot_deg_le_lem_206
    _ = PolynomialRingsNs606 * r := Real.sqrt_sq (by positivity)

end ArtinDedekindLSeries.ConvexMeasureNs510
